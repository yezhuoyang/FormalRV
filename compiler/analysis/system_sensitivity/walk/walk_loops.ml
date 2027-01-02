(* The loops of a walk.  A loop whose body costs the same at every trip is walked once. *)

open Formalrv_compile
open Walk_costs
open Contract_nodes

type t = {
  decls : (string, declaration) Hashtbl.t;
  placing : (string, Names.t) Hashtbl.t;
  trip_limit : int;
  capture_plan : bool;
  kept : (string * string) list;  (** loops, as gadget and binder, that are never relocated *)
  values : Walk_values.t;
  relocated : Relocated_loops.t;
  read : Names.t Node_cache.t;  (** the names that a node's work reads *)
  place : Names.t Node_cache.t;  (** the names that place its cells *)
}

type loop = { binder : string; lower : Gexpr.idx; upper : Gexpr.idx; body : node }

let create ~trip_limit ~capture_plan ~kept decls placing (relocated : Relocated_loops.t) : t =
  {
    decls;
    placing;
    trip_limit;
    capture_plan;
    kept;
    values = relocated.values;
    relocated;
    read = Node_cache.create 1024;
    place = Node_cache.create 1024;
  }

let once names (node : node) (compute : node -> Names.t) : Names.t =
  match Node_cache.find_opt names node with
  | Some found -> found
  | None ->
      let found = compute node in
      Node_cache.add names node found;
      found

let reads (t : t) (binder : string) body = Names.mem binder (once t.read body (dependencies t.decls))
let placing (t : t) body = once t.place body (placements t.decls t.placing)

(* Counts the trips that a loop walks one by one. *)
let visit (t : t) (what : string) (trips : int) : unit =
  let stats = t.values.report.stats in
  if trips > t.trip_limit - stats.trips_visited then refuse what;
  stats.trips_visited <- stats.trips_visited + trips

let note_collapsed (t : t) : unit =
  let stats = t.values.report.stats in
  stats.loops_collapsed <- stats.loops_collapsed + 1

(* The sum of [trip 0 .. trip (trips - 1)] *)
let sum combine trips trip =
  let total = ref zero in
  for k = 0 to trips - 1 do
    total := combine !total (trip k)
  done;
  !total

(* A loop whose upper end is a bound only reserves its trip: the plan keeps both outcomes. *)
let reserved (t : t) ~(bound_only : bool) (cost : summary) : summary =
  if not (bound_only && t.capture_plan) then cost
  else
    let report = t.values.report in
    report.stats.unknown_branches <- report.stats.unknown_branches + 1;
    Walk_report.note report "Captured zero-or-one loop reservations retain an unresolved execution envelope.";
    branch_bound zero cost

(* ---- Batches of a parallel candidate ---- *)

(* [trips] equal trips in batches of [capacity], the batches in order *)
let equal_batches ~trips ~capacity (one : summary) : summary =
  let all = repeat ~parallel:true trips one in
  let full =
    repeated_plan ~parallel:false (trips / capacity) (repeated_plan ~parallel:true capacity one.ordered_plan)
  in
  let rest = repeated_plan ~parallel:true (trips mod capacity) one.ordered_plan in
  let batches = 1 + ((trips - 1) / capacity) in
  { all with span = Q.mul (Q.of_int batches) one.span; ordered_plan = sequence_plan full rest }

let batches ~trips ~capacity trip : summary =
  let batch number =
    let first = number * capacity in
    sum parallel (min capacity (trips - first)) (fun k -> trip (first + k))
  in
  sum serial (1 + ((trips - 1) / capacity)) batch

(* A loop whose trips run together as far as [probe] admits; as any other loop when it admits none. *)
let candidate (t : t) ~walk env { binder; lower; upper; body } probe : summary =
  let report = t.values.report in
  let first = Walk_values.required t.values env ("parallel candidate lower bound " ^ binder) lower in
  let last, bound_only = Walk_values.loop_upper t.values env ~lower:first binder upper in
  let with_value = function name, Some value -> Some (name, value) | _, None -> None in
  match probe (List.filter_map with_value env) first last with
  | None -> walk env (Loop (binder, lower, upper, false, body))
  | Some capacity ->
      if capacity <= 0 then refuse "nonpositive parallel candidate capacity";
      report.stats.parallel_loops <- report.stats.parallel_loops + 1;
      Walk_report.note report
        "Additional parallel loops are admitted by the supplied support checker, with contiguous \
         capacity-limited batches; factory inventory between batches is not modeled.";
      let trips = max 0 (last - first) in
      let trip k = walk ((binder, Some (first + k)) :: env) body in
      let cost =
        if trips = 0 then zero
        else if reads t binder body then begin
          visit t ("parallel candidate visit limit: " ^ binder) trips;
          batches ~trips ~capacity trip
        end
        else begin
          note_collapsed t;
          equal_batches ~trips ~capacity (trip 0)
        end
      in
      reserved t ~bound_only cost

(* ---- Ordinary and relocated loops ---- *)

(* The binder hides a name of the frame that moves; it moves itself only in a relocated loop. *)
let with_binder (t : t) (binder : string) slopes (f : unit -> 'a) : 'a =
  Relocated_loops.with_moving t.relocated (slopes @ List.remove_assoc binder t.relocated.moving) f

let ordinary (t : t) ~walk env ~parallel:is_parallel ~trips ~(value : int -> int) binder body : summary =
  let trip k = with_binder t binder [] (fun () -> walk ((binder, Some (value k)) :: env) body) in
  if trips = 0 then zero
  else if reads t binder body || Names.mem binder (placing t body) then begin
    visit t ("cost-varying loop visit limit: " ^ binder) trips;
    sum (if is_parallel then parallel else serial) trips trip
  end
  else begin
    note_collapsed t;
    let mark = t.relocated.relocated in
    let one = trip 0 in
    (* every trip runs the loops relocated inside on the same cells *)
    if trips >= 2 then
      t.relocated.repeated <- List.map fst (Relocated_loops.since t.relocated mark) @ t.relocated.repeated;
    repeat ~parallel:is_parallel trips one
  end

(* A loop whose cells move with the trip.  The plan opens each trip with the loop's charge.  The body is walked
   once, at the first trip, when its work is the same at every trip, and trip by trip otherwise. *)
let relocate (t : t) ~walk env ~gadget ~trips ~first low binder body : summary =
  let loops = t.relocated in
  let around = loops.around and moving = loops.moving in
  let place name =
    let slopes = Option.value ~default:[] (List.assoc_opt name moving) in
    (name, Option.map (Relocated_loops.at_first loops slopes) (Option.join (List.assoc_opt name env)), slopes)
  in
  let identity =
    ( List.map (fun (l : Relocated_loops.loop) -> l.number) around,
      trips,
      (binder, Some (Relocated_loops.at_first loops low first), low)
      :: List.map place (Names.elements (Names.remove binder (placing t body))) )
  in
  let loop = { Relocated_loops.number = Relocated_loops.number loops body identity; trips; trip = 0 } in
  Relocated_loops.ran loops loop.number;
  let opening =
    if t.capture_plan then
      { zero with ordered_plan = Some (Plan_charges [ (trip_tag, Z.of_int loop.number) ]) }
    else zero
  in
  let slopes = [ (binder, Relocated_loops.mix 1 low 1 [ (loop.number, 1) ]) ] in
  let trip k =
    loop.trip <- k;
    serial opening (with_binder t binder slopes (fun () -> walk ((binder, Some (first + k)) :: env) body))
  in
  loops.around <- loop :: around;
  let cost =
    Fun.protect
      ~finally:(fun () -> loops.around <- around)
      (fun () ->
        if reads t binder body then begin
          visit t ("cost-varying loop visit limit: " ^ binder) trips;
          sum serial trips trip
        end
        else begin
          note_collapsed t;
          repeat ~parallel:false trips (trip 0)
        end)
  in
  loops.relocated <- (loop.number, (gadget, binder)) :: loops.relocated;
  cost

let loop (t : t) ~walk env ~gadget ~(descending : bool) ~parallel:is_parallel { binder; lower; upper; body } :
    summary =
  let stats = t.values.report.stats in
  let first = Walk_values.required t.values env ("loop lower bound " ^ binder) lower in
  let last, bound_only = Walk_values.loop_upper t.values env ~lower:first binder upper in
  let trips = max 0 (last - first) in
  if is_parallel then stats.parallel_loops <- stats.parallel_loops + 1;
  let value k = if descending then last - 1 - k else first + k in
  let ordinary () = ordinary t ~walk env ~parallel:is_parallel ~trips ~value binder body in
  let stays = trips < 2 || descending || is_parallel || List.mem (gadget, binder) t.kept in
  let cost =
    if stays || not (Names.mem binder (placing t body)) then ordinary ()
    else
      let mark = t.relocated.relocated in
      let low = Option.value ~default:[] (Relocated_loops.slope t.relocated env lower) in
      try relocate t ~walk env ~gadget ~trips ~first low binder body
      with Relocated_loops.Unmovable ->
        t.relocated.relocated <- mark;
        if t.capture_plan then
          Printf.eprintf
            "loop %s of %s is walked as any other: a placement of its source cells does not move by a fixed \
             slope\n\
             %!"
            binder gadget;
        ordinary ()
  in
  reserved t ~bound_only cost
