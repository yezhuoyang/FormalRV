(* `independent-trips` (Loop_windows.independent_trips): loops of calls whose trips are proved disjoint run several trips
   at once. *)

open Gexpr
open Sysc_ir
module M = Sysc_machine
open Service_demand
open Service_load
open Derived_contract
open Schedule_profile
open Span_bounds
open Footprints
open Packed_items
open Loop_windows
open Conflicts
open Body_scope

(* The body's calls, when it is nothing else *)
let only_calls (body : prog) : (string * idx list) list =
  let statements = items body in
  let calls = List.filter_map (function Call (name, args) -> Some (name, args) | _ -> None) statements in
  if List.compare_lengths calls statements = 0 then calls else []

let rec has_sum : idx -> bool = function
  | Sum _ | IfLt _ | RecBand _ -> true
  | e -> List.exists has_sum (children e)

(* The body was scheduled as barrier calls that leave the live count as it was, and the trip's span and the count are the
   same in every trip of this loop and of those around it. *)
let regular ~calls v lo hi ~(trips : idx) ~(trip : idx) ~(live_after : int option) : bool =
  let indices = v :: List.map (fun (w, _, _) -> w) !enclosing_loops in
  calls <> []
  && fst !last_body = List.length calls
  && snd !last_body = []
  && live_after = Some 0
  && (not (has_sum trip))
  && (not (List.mem v (expr_vars lo @ expr_vars hi)))
  && not (List.exists (fun w -> List.mem w (expr_vars trip @ expr_vars trips)) indices)

(* What one call may take: its footprint and its arguments by formal, the services of its contract and its private
   ancillas *)
type taken = { cells : fp list * (string * idx) list; services : int array; ancillas : int }

(* None: one of them is unknown, or the call alone is above the machine *)
let call_takes ctx (cap : int array) (name, args) : taken option =
  match
    ( Hashtbl.find_opt footprints name,
      Hashtbl.find_opt ctx.formals name,
      call_services name,
      private_bound ctx name args )
  with
  | Some (Some footprint), Some formals, Some services, Some ancillas
    when List.length formals = List.length args && Array.for_all2 ( <= ) services cap ->
      Some { cells = (footprint, List.combine formals args); services; ancillas }
  | _ -> None

(* [k] trips at once, each holding at most one call's contract ([services], [ancillas]), which the machine and the room
   that the enclosing scopes leave admit by the choice of [k]; and each call at its printed peaks *)
let charge ({ live; _ } as scope : t) ~calls ~(trips : idx) ~(services : int array) ~(ancillas : int)
    (k : int) =
  incr c6_checked;
  raise_unit_peaks ~times:k services;
  if ancillas > 0 then note_peak (Option.map (fun l -> l + (k * ancillas)) !live);
  let printed = List.map (fun (name, _) -> printed_of name (Option.get (call_services name))) calls in
  let most i = List.fold_left (fun m d -> max m d.(i)) 0 printed in
  let patch acc (name, _) =
    match (acc, Option.join (Hashtbl.find_opt printed_patch_peaks name)) with
    | Some m, Some x -> Some (max m x)
    | _ -> None
  in
  printed_trips scope ~count:trips k (Array.init M.n_services most) (List.fold_left patch (Some 0) calls)

let note_condition v calls (k : int) : unit =
  trip_conditions :=
    Printf.sprintf
      "%s: the trips of the loop over `%s` (calls %s) touch disjoint cells at every distance, proved by P6 \
       (independent-trips); up to %d at once"
      !current_unit v
      (String.concat ", " (List.sort_uniq compare (List.map fst calls)))
      k
    :: !trip_conditions

(* More accesses than this are not compared. *)
let most_entries = 512

(* The period and the length of a loop whose trips may overlap, or None (the loop stays serial).  Called after the body
   was scheduled (`last_body` is the body's). *)
let independent_loop ({ ctx; _ } as scope : t) v lo hi (body : prog) (trip : idx) (live_after : int option) :
    (idx * idx) option =
  (* `closed-spans`: a closed trip span is its value *)
  let trip = match closed_value trip with Some n -> Lit n | None -> trip in
  let calls = only_calls body and trips = count_bound lo hi in
  let cap = capacity_of ctx.m in
  let taken =
    if regular ~calls v lo hi ~trips ~trip ~live_after then List.map (call_takes ctx cap) calls else []
  in
  if taken = [] || List.mem None taken then None
  else
    let taken = List.filter_map Fun.id taken in
    let services =
      Array.init M.n_services (fun i -> List.fold_left (fun m t -> max m t.services.(i)) 0 taken)
    in
    let ancillas = List.fold_left (fun m t -> max m t.ancillas) 0 taken in
    let cells = List.map (fun t -> t.cells) taken in
    let entries = List.fold_left (fun n (footprint, _) -> n + List.length footprint) 0 cells in
    let most =
      let held =
        if ancillas = 0 then max_int
        else Option.fold ~none:0 ~some:(fun r -> r / ancillas) (inner_budget scope)
      in
      min !trips_cap (min (Trip_load.most_within cap services) held)
    in
    if most < 2 || entries > most_entries || not (Disjoint_trips.proved { v; lo; hi } cells) then None
    else
      let bound = match literal trips with Some n -> Some n | None -> upper trips in
      let k, period =
        match bound with
        | Some n when n <= most -> (n, Lit 0)
        | _ -> (most, Trip_periods.unless_few ~trips ~most (Div (Add (trip, Lit (most - 1)), Lit most)))
      in
      (* a period that reads the index would be read as a declared step *)
      if Sys_ast.declared_step v period then None
      else begin
        charge scope ~calls ~trips ~services ~ancillas k;
        note_condition v calls k;
        Some (period, Trip_periods.length trips ~period trip)
      end
