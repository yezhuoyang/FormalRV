(* The late placement of a segment (always on): a classical record operation (a parity or a decode) moves to the
   latest start that delays no later operation it depends with and keeps the segment's end and every service within the
   machine.  A read of records another unit or trip writes then waits where it is used, not at the segment's start, so
   a pipelined caller's port windows stay short.  With `late_items` other items move as well (`movable`). *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand
open Dependences
open Service_load
open Schedule_profile
open Footprints
open Packed_items
open Loop_windows
open Conflicts
open Body_scope
open Segment_state

(* moves keep the unit within its authored contract too; a routes entry of 0 means the machine sets no route limit *)
let move_capacity ctx =
  match !unit_contract with
  | Some c when !late_items ->
      Array.mapi (fun k m -> if k = 6 && c.(k) = 0 then m else min m c.(k)) (capacity_of ctx.m)
  | None when !late_items && !unit_derived ->
      let seg = segment_peaks () in
      Array.mapi (fun k m -> min m (max unit_peaks.(k) seg.(k))) (capacity_of ctx.m)
  | _ -> capacity_of ctx.m

let is_round_unit n = Expand_env.is_round_helper n || Window_slots.is_window_unit n || Lattice_unit.is_unit n

(* `late-prep`: the rounds that follow a preparation (`Expand_maintenance.reencode`), on a block that
   is no data block *)
let private_prep (lp : lpacked) =
  !late_prep
  && (match lp.lprog with
     | S.ForRange (v, _, _, _, _) -> String.starts_with ~prefix:Expand_maintenance.reencode_binder v
     | _ -> false)
  && List.for_all (fun (a : access) -> a.space <> "data") lp.lacc

(* which items of the segment may move *)
let movable (items : item array) (accesses : access list Lazy.t array) : item -> bool =
  let late = !late_items in
  (* `late-requests`: a release of a request's workspace *)
  let workspace_release =
    lazy
      (let bases =
         Array.fold_left
           (fun acc it ->
             match it with SOp (Magic (_, _, (QA e | QP e) :: _), _) -> fold e :: acc | _ -> acc)
           [] items
       in
       fun base -> !late_requests && List.mem (fold base) bases)
  in
  (* `spacelike-trips`: whether some item of the segment reads a record band *)
  let read_bands =
    lazy
      (let reads =
         Array.to_list
           (Array.map (fun a -> List.filter (fun (x : access) -> not x.write) (Lazy.force a)) accesses)
       in
       let reads = List.concat reads in
       fun (b : band) ->
         let w = baccess true b in
         List.exists (fun (x : access) -> x.space = w.space && Address_separation.may_overlap x.sp w.sp) reads)
  in
  function
  (* `call-windows`: an outcome another unit reads is published as soon as it is decoded *)
  | SOp (Parity (_, _, _, _, BS _, _), _) when !call_windows -> false
  (* `spacelike-trips`: in a trip, a parity whose record no item of the segment reads is the carry's frame
     condition for the next trip (the export copy): it is published as soon as it is computed, so the next
     trip may read it then, not at this trip's end *)
  | SOp (Parity (_, _, _, _, dst, _), _)
    when !spacelike_trips && is_spacelike_trip !current_unit && not (Lazy.force read_bands dst) ->
      false
  | SOp ((Parity _ | Decode _), f) -> f.demand <> None && literal f.dur <> None
  | SOp (Meas _, _) when !early_readouts && not (is_round_unit !current_unit) -> false
  | SLoop lp when !early_readouts && (not (is_round_unit !current_unit)) && measures_only lp.lprog -> false
  | SOp ((Meas _ | Frame _ | G1 _), f) when late -> f.demand <> None && literal f.dur <> None
  | SOp (Magic _, f) when late && !late_requests -> f.demand <> None && literal f.dur <> None
  | SOp (RelA (base, _, _), _) when !prompt_releases && not (Lazy.force workspace_release base) -> false
  (* a later release would hold a patch past the load `patch-loads` gave back *)
  | SOp (RelA (_, _, true), _) when !patch_loads -> false
  | SOp ((ReqA (_, n, _) | RelA (_, n, _)), f) when late ->
      f.demand <> None && literal f.dur <> None && literal n <> None
  | SLoop lp when late -> lp.lslots = 0 || !late_holders || private_prep lp
  | SCall pk when late -> pk.pslots = 0 || !late_holders
  | _ -> false

(* the ancillas an item holds over its own window (a packed call or loop) *)
let slots_of = function SCall pk -> pk.pslots | SLoop lp -> lp.lslots | SOp _ -> 0
let demand_of = function SOp (_, f) -> Option.get f.demand | SCall pk -> pk.pdemand | SLoop lp -> lp.ldemand

(* a request opens its ancillas where it starts, a release closes them *)
let live_delta = function
  | SOp (ReqA (_, n, p), _) -> Option.value ~default:0 (request_live n p)
  | SOp (RelA (_, n, p), _) -> -Option.value ~default:0 (request_live n p)
  | SOp (Magic (_, _, work), _) when !late_requests -> List.length work
  | _ -> 0

let same_item a b =
  match (a, b) with
  | SOp (_, f1), SOp (_, f2) -> f1 == f2
  | SLoop a, SLoop b -> a == b
  | SCall a, SCall b -> a == b
  | _ -> false

(* The live events by position, and the positions of each (time, delta): a move shifts the first entry of the list
   that matches, the least position of its key; equal entries are interchangeable. *)
module Live_events = struct
  type t = { events : (int * int) array; at : (int * int, IS.t) Hashtbl.t Lazy.t; mutable moved : bool }

  let positions h key = Option.value ~default:IS.empty (Hashtbl.find_opt h key)

  let create () =
    let events = Array.of_list !live_events in
    let at =
      lazy
        (let h = Hashtbl.create ((2 * Array.length events) + 1) in
         Array.iteri (fun p e -> Hashtbl.replace h e (IS.add p (positions h e))) events;
         h)
    in
    { events; at; moved = false }

  let shift t ((_, delta) as key) time =
    let h = Lazy.force t.at in
    let ps = positions h key in
    if not (IS.is_empty ps) then begin
      let p = IS.min_elt ps and key' = (time, delta) in
      Hashtbl.replace h key (IS.remove p ps);
      Hashtbl.replace h key' (IS.add p (positions h key'));
      t.events.(p) <- key';
      t.moved <- true
    end

  let write_back t = if t.moved then live_events := Array.to_list t.events
end

(* the latest start of item [i], its services [d] and lead given, that fits [cap] and the live budget; its start [t]
   when there is none after it.  Its window is committed at the start found. *)
let latest_start { scope = { budget; _ }; live0; _ } ~cap it ~from:t ~latest dur =
  let d = demand_of it and dl = live_delta it and n = slots_of it and lead = item_lead it in
  (* a release held later keeps its ancillas live meanwhile, within the budget *)
  let live_ok t' =
    match (budget, live0) with
    | Some b, Some l when n > 0 ->
        (* its ancillas at the new window, the old window given back *)
        l + max_level_in (add_range !live_profile t (t + dur) (-n)) t' (t' + dur) + n <= b
    | Some b, Some l when dl < 0 -> l + max_level_in !live_profile t t' - dl <= b
    | _ -> true
  in
  commit_lead d t dur lead (-1);
  let t' = match fits_lead cap d latest dur lead with None when live_ok latest -> latest | _ -> t in
  commit_lead d t' dur lead 1;
  t'

(* the live events and the level of an item moved from [t] to [t'] > [t] *)
let move_live events it dur t t' =
  let dl = live_delta it and n = slots_of it in
  if dl <> 0 then begin
    (* -dl from t on, then +dl from t' > t on: the levels in [t, t') less dl, with breakpoints at t and t' (the same
       map, touching only [t, t')) *)
    live_profile := add_range !live_profile t t' (-dl);
    Live_events.shift events (t, dl) t'
  end;
  if n > 0 then begin
    (* the window of its own ancillas moves with it: both live events *)
    live_profile := add_range (add_range !live_profile t (t + dur) (-n)) t' (t' + dur) n;
    Live_events.shift events (t, n) t';
    Live_events.shift events (t + dur, -n) (t' + dur)
  end

(* the entries of an item moved from [t] to [t'], the last of them at position [last] *)
let move_entries infos it last dur t t' =
  let move p ~from ~until ~dur =
    let it', u, du, r, d, dl = infos.(p) in
    if same_item it' it && u = from && du = dur then infos.(p) <- (it', until, du, r, d, dl)
  in
  if slots_of it > 0 then begin
    move (last - 1) ~from:t ~until:t' ~dur;
    move last ~from:(t + dur) ~until:(t' + dur) ~dur:0
  end
  else move last ~from:t ~until:t' ~dur

(* moves the items, the last one first; `start` and the entries of the segment are then the final ones *)
let run ({ scope = { ctx; _ }; finish; infos; _ } as segment : t) (items : item array)
    ({ start; entry; guard_of; _ } : Early_placement.placement) : unit =
  let n_items = Array.length items in
  let accesses = Array.map (fun it -> lazy (item_accesses ctx it)) items in
  let movable = movable items accesses and cap = move_capacity ctx in
  let entries = Array.of_list (List.rev !infos) in
  prof "placement late" (fun () ->
      (* the items after i with their final starts, indexed: the least start of one that conflicts with i (`Late_index`) *)
      let passed = Late_index.create () in
      let first_movable =
        let rec go k = if k >= n_items || movable items.(k) then k else go (k + 1) in
        go 0
      in
      let events = Live_events.create () in
      for i = n_items - 1 downto 0 do
        let it = items.(i) in
        if movable it then begin
          let dur = Early_placement.item_span it and t = start.(i) in
          let user =
            prof "placement late scan" (fun () -> Late_index.query passed (Lazy.force accesses.(i)))
          in
          (* a guard's selector read ends by the guard's start (its final one: the guard is a later item) *)
          let guard = if guard_of.(i) >= 0 then start.(guard_of.(i)) else max_int in
          let latest =
            (* an item that holds ancillas moves only toward a later item that uses it *)
            if slots_of it > 0 && user = max_int then t else min !finish (min user guard) - dur
          in
          if latest > t then begin
            let t' = latest_start segment ~cap it ~from:t ~latest dur in
            if t' <> t then begin
              start.(i) <- t';
              move_live events it dur t t';
              prof "placement late lists" (fun () -> move_entries entries it entry.(i) dur t t')
            end
          end
        end;
        (* i at its final start, for the movable items before it *)
        if i > first_movable then
          prof "placement late index" (fun () -> Late_index.add passed (Lazy.force accesses.(i)) start.(i))
      done;
      Live_events.write_back events);
  infos := List.rev (Array.to_list entries)
