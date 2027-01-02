(* The period of a loop whose trips overlap, and its length. *)

open Gexpr
open Sysc_ir
open Service_demand
open Loop_windows

(* A bound of the trip count free of the enclosing loops' indices, innermost first *)
let count_over_enclosing (trips : idx) : idx option =
  List.fold_left
    (fun bound (w, lo, hi) -> Option.bind bound (fun e -> Gexpr.bound_over ~v:w ~lo ~hi e))
    (Some trips) !enclosing_loops
  |> Option.map fold

(* `adaptive-pitch` on a loop whose trips conflict at no distance (see `adaptive_pitch`): all trips at once while no more
   than [most] of them run, else the pitch.  None: the pitch for every count *)
let adaptive (charge : Flight_charge.t) (v : string) (trips : idx) (pitch : int) : (idx * int option) option =
  let { Flight_limits.live; budget; _ } = charge.flight in
  let most = Flight_limits.at_once charge.flight in
  if live > 0 && budget = None then None
  else if most = max_int then
    (* no trip holds a service with a limit or a budgeted ancilla *)
    Some (Lit 0, None)
  else
    Option.bind (count_over_enclosing trips) @@ fun bound ->
    (* a literal bound: presences at most 1, `x % m` at most m - 1, `a - b` at most a *)
    match if lit bound = None then upper bound else lit bound with
    | Some k when k <= most -> Some (Lit 0, Flight_charge.together charge k)
    | Some _ -> None
    | None ->
        let binders = v :: List.map (fun (w, _, _) -> w) !enclosing_loops in
        let period = Trip_periods.unless_few ~trips:bound ~most (Lit pitch) in
        if List.exists (fun w -> List.mem w binders) (expr_vars bound) || Sys_ast.declared_step v period then
          None
        else begin
          ignore (Flight_charge.together charge most);
          Some (period, Flight_charge.apart charge pitch)
        end

(* The period, the length and the decoders the trips hold together, where holds are tracked *)
let schedule (charge : Flight_charge.t) (v : string) (trips : idx) (found : Pipelining.piped) :
    idx * idx * int option =
  let period, held =
    match if !adaptive_pitch && found.free then adaptive charge v trips found.pitch else None with
    | Some adapted -> adapted
    | None -> (Lit found.pitch, Flight_charge.apart charge found.pitch)
  in
  (period, Trip_periods.length trips ~period (Lit charge.flight.span), held)
