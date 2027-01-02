(* The longest path: the walk of a prepared plan from the empty state.

   A shared call's result is reused for every entry with the same relative frontier on its wires and records; a repeated
   body skips whole cycles once its relative frontier recurs. *)

open Gap_floor
open Unit_forms

type t = {
  lp : Unit_forms.t;
  st : state;
  guards : Guards_around.t;
  contents : Plan_contents.t;
  results : Shared_results.t;
  visited : (int, unit) Hashtbl.t; (* the shared calls walked at least once *)
  instance_frames : (int, int list) Hashtbl.t;
  call_frames : (int, int list) Hashtbl.t;
  mutable depth : int; (* of the call being walked *)
}

let create lp : t =
  let st =
    {
      frontier = Array.make 4096 0;
      wmark = Array.make 4096 0;
      amark = Array.make 4096 0;
      epoch_of = Array.make 4096 0;
      epochs = Array.make 16 0;
      ranges = Hashtbl.create 64;
      makespan = 0;
      counts = Hashtbl.create 16;
    }
  in
  {
    lp;
    st;
    guards = Guards_around.create lp st;
    contents = Plan_contents.create lp;
    results = Shared_results.create ();
    visited = Hashtbl.create 4096;
    instance_frames = Hashtbl.create 1024;
    call_frames = Hashtbl.create 1024;
    depth = 0;
  }

(* The frames that a call starts afresh. *)
let frames_opened (t : t) (call : int) body : int list =
  if Hashtbl.length t.lp.scopes = 0 then []
  else
    match Hashtbl.find_opt t.call_frames call with
    | Some frames -> frames
    | None ->
        let frames = Plan_records.body_scopes t.lp t.instance_frames body in
        Hashtbl.add t.call_frames call frames;
        frames

(* The cells of relocated loop [id] are fresh at each trip. *)
let enter_loop (t : t) (id : int) : unit =
  Option.iter (enter_scope t.st) (Hashtbl.find_opt t.lp.scopes (loop_scope id))

(* the relocated loops whose trip a plan opens first *)
let loops_opened (p : Walk_costs.execution_plan) : int list =
  match p with
  | Plan_charges charges | Plan_seq (Plan_charges charges, _) ->
      List.filter_map (fun (tag, n) -> if tag = Walk_costs.trip_tag then Some (Z.to_int n) else None) charges
  | _ -> []

let charge (t : t) (tag, n) : unit =
  if tag = Unit_keys.id_tag then begin
    let floor = Guards_around.floor t.guards in
    Unit_application.apply ~floor t.lp t.st (Z.to_int n);
    Guards_around.check_unwritten t.guards floor
  end
  else if tag = Walk_costs.trip_tag then enter_loop t (Z.to_int n)

let key_of (t : t) wires recs : Relative_frontier.t =
  Relative_frontier.of_body t.lp t.st ~guard_floor:(Guards_around.floor t.guards) wires recs

let reuse (t : t) ~base wires recs (result : Shared_results.result) : unit =
  let lp = t.lp in
  lp.memo_hits <- lp.memo_hits + 1;
  lp.shared_hits <- lp.shared_hits + 1;
  if lp.shared_hits land 1023 = 0 then Walk_progress.report lp;
  let floor = Guards_around.floor t.guards in
  Shared_results.apply lp t.st ~base wires recs result;
  Guards_around.check_unwritten t.guards floor

(* One trip of a loop, kept to recognize its relative frontier when it comes again. *)
type kept_trip = {
  trip : Z.t;
  hash : int;
  key : int array;
  base : int;
  counts : (int * Z.t) list; (* the service counts before it *)
}

let keep (t : t) (trip : Z.t) (key : Relative_frontier.t) : kept_trip =
  { trip; hash = key.hash; key = key.build (); base = key.base; counts = snapshot t.st }

(* Trip [now] of [trips] starts from the relative frontier of [kept]: as many whole periods as fit are skipped.  The
   number of trips skipped. *)
let skip_periods (t : t) ~(trips : Z.t) ~(now : Z.t) ~(base : int) wires recs (kept : kept_trip) : Z.t =
  let st = t.st in
  let period = Z.sub now kept.trip in
  let cycles = Z.div (Z.sub trips now) period in
  if Z.sign cycles > 0 then begin
    let shift = Z.mul cycles (Z.of_int (base - kept.base)) in
    if not (Z.fits_int shift) then fail "time beyond machine integers";
    let shift = Z.to_int shift in
    Relative_frontier.shift t.lp st wires recs shift;
    st.makespan <- st.makespan + shift;
    add_zcounts st ~times:cycles (counts_since st kept.counts)
  end;
  Z.mul cycles period

let rec go (t : t) (p : Walk_costs.execution_plan) : unit =
  match p with
  | Plan_empty -> ()
  | Plan_charges charges -> List.iter (charge t) charges
  | Plan_seq (a, b) ->
      go t a;
      go t b
  | Plan_envelope (Plan_charges charges, b) when Guards_around.is_guard charges ->
      Guards_around.under t.guards charges (fun () -> go t b)
  (* Both alternatives are reserved: removing events never lengthens a path. *)
  | Plan_envelope (a, b) ->
      go t a;
      go t b
  | Plan_shared (id, b) when not (Hashtbl.mem t.visited id) ->
      Hashtbl.add t.visited id ();
      call t id b
  | Plan_shared (id, b) -> call_again t p id b
  | Plan_repeat (trips, b) -> repeat t trips b
  | Plan_parallel _ | Plan_parallel_repeat _ ->
      fail "parallel plans are composed by their dependencies, not declared"

(* A call starts its gadget's frame afresh. *)
and call (t : t) (id : int) body : unit =
  List.iter (enter_scope t.st) (frames_opened t id body);
  t.depth <- t.depth + 1;
  go t body;
  t.depth <- t.depth - 1

(* A shared call walked before: its result from the same relative frontier is used again. *)
and call_again (t : t) node id body : unit =
  let wires, recs = Plan_contents.of_node t.contents node in
  let key = key_of t wires recs in
  if key.base < t.lp.d_max then call t id body
  else
    match Shared_results.find t.results id key with
    | Some result -> reuse t ~base:key.base wires recs result
    | None ->
        (* the key of the entry, built before the call moves the frontier *)
        let entry = key.build () in
        let result = Shared_results.of_call t.st ~base:key.base wires recs (fun () -> call t id body) in
        Shared_results.store t.results id ~depth:t.depth ~hash:key.hash entry result

(* The recurrence by Brent's method: one stored key, of trip [j], which every later trip's key is compared with in
   place; the key is stored anew [span] trips after [j], [span] doubling.  Any period is found, once [span] reaches it
   and [j] is past the loop's start, and a key (as wide as the body's wires and records) is built a logarithmic number of
   times, not once a trip.  Skipping whole periods from any recurrence is exact, so where it is found changes no result.

   Finishes inside the loop are tracked apart, so a skipped cycle shifts only them. *)
and repeat (t : t) (trips : Z.t) body : unit =
  let st = t.st in
  let wires, recs = Plan_contents.of_node t.contents body in
  let outer = st.makespan in
  st.makespan <- 0;
  let opened = loops_opened body in
  let now = ref Z.zero and kept = ref None and span = ref Z.one in
  let look_for_recurrence (key : Relative_frontier.t) =
    match !kept with
    | None -> kept := Some (keep t !now key)
    | Some k when k.hash = key.hash && key.equal k.key ->
        let skipped = skip_periods t ~trips ~now:!now ~base:key.base wires recs k in
        if Z.sign skipped > 0 then begin
          now := Z.add !now skipped;
          kept := None;
          span := Z.one
        end
    | Some k when Z.geq (Z.sub !now k.trip) !span ->
        span := Z.add !span !span;
        kept := Some (keep t !now key)
    | Some _ -> ()
  in
  while Z.lt !now trips do
    (* a relocated loop's cells are fresh at each trip, before its key *)
    List.iter (enter_loop t) opened;
    let key = key_of t wires recs in
    if key.base >= t.lp.d_max then look_for_recurrence key;
    if Z.lt !now trips then begin
      go t body;
      now := Z.succ !now
    end
  done;
  st.makespan <- imax outer st.makespan

(* The longest path of a prepared plan, and the service counts. *)
let walk lp (plan : Walk_costs.execution_plan) : int * (int * Z.t) list =
  let t = create lp in
  go t plan;
  let latest = Array.fold_left imax t.st.makespan t.st.frontier in
  (Array.fold_left imax latest t.st.amark, snapshot t.st)
