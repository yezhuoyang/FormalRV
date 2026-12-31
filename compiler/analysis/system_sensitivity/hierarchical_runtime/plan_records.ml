(* The longest path, a plan: records that order nothing, what a plan touches, and the frames of its calls. *)

open Gap_floor
open Unit_forms

(* Plans are DAGs: a node is identified physically. *)
module Node_key = Hashtbl.Make (struct
  type t = Layer_walk.execution_plan

  let equal = ( == )
  let hash = Hashtbl.hash
end)

let iter_ids f (i : instance) =
  Array.iter f i.records;
  Array.iter f i.runs

(* Records that order nothing are dropped: a single record no unit writes
   (two accesses conflict only when one writes; a run may be written through
   an overlapping run, so runs stay), a band write no band read of its
   call's register overlaps (no later unit reads it), and a band read no write
   overlaps (no earlier unit wrote those bits). *)
let drop_inert lp =
  let written = Array.make (Hashtbl.length lp.record_index) false in
  let form_writes = Hashtbl.create 64 in
  Hashtbl.iter
    (fun _ (i : instance) ->
      let f = Hashtbl.find lp.forms i.form in
      let w =
        match Hashtbl.find_opt form_writes i.form with
        | Some w -> w
        | None ->
            let w = Array.make f.nrecords false in
            Array.iter (fun (e : Prog_events.event) -> Array.iter (fun x -> w.(x) <- true) e.writes) f.events;
            Hashtbl.add form_writes i.form w;
            w
      in
      Array.iteri (fun k id -> if w.(f.named.(k)) then written.(id) <- true) i.records)
    lp.instances;
  (* Program_all is written by every program cell's write *)
  if lp.program_all >= 0 then
    Hashtbl.iter
      (fun _ id -> if written.(id) && program_cell lp id then written.(lp.program_all) <- true)
      lp.record_index;
  let unwritten = ref 0 in
  Hashtbl.iter
    (fun _ id ->
      let k = lp.record_kind.(id) in
      if k = k_marks && not written.(id) then (
        lp.record_kind.(id) <- k_dropped;
        incr unwritten))
    lp.record_index;
  let ranges = Hashtbl.create 16 in
  let add dir s reg lo hi =
    Hashtbl.replace ranges (dir, s, reg)
      ((lo, hi) :: Option.value ~default:[] (Hashtbl.find_opt ranges (dir, s, reg)))
  in
  Hashtbl.iter
    (fun key _ ->
      match key with
      | K_band_read (s, reg, lo, hi) -> add 0 s reg lo hi
      | K_band_write (s, reg, lo, hi) -> add 1 s reg lo hi
      | _ -> ())
    lp.record_index;
  (* per direction and register: ranges sorted by lower end, with the largest
     upper end so far *)
  let sorted = Hashtbl.create 16 in
  Hashtbl.iter
    (fun k l ->
      let a = Array.of_list l in
      Array.sort compare a;
      let top = Array.make (Array.length a) min_int in
      Array.iteri (fun i (_, hi) -> top.(i) <- imax hi (if i = 0 then min_int else top.(i - 1))) a;
      Hashtbl.replace sorted k (a, top))
    ranges;
  let overlaps dir s reg lo hi =
    match Hashtbl.find_opt sorted (dir, s, reg) with
    | None -> false
    | Some (a, top) ->
        (* the last range starting below hi *)
        let rec last l r =
          if l >= r then l - 1
          else
            let m = (l + r) / 2 in
            if fst a.(m) < hi then last (m + 1) r else last l m
        in
        let i = last 0 (Array.length a) in
        i >= 0 && top.(i) > lo
  in
  let dropped = ref 0 in
  Hashtbl.iter
    (fun key id ->
      match key with
      | K_band_read (s, reg, lo, hi) when not (overlaps 1 s reg lo hi) ->
          lp.record_kind.(id) <- k_dropped;
          incr dropped
      | K_band_write (s, reg, lo, hi) when not (overlaps 0 s reg lo hi) ->
          lp.record_kind.(id) <- k_dropped;
          incr dropped
      | _ -> ())
    lp.record_index;
  (!unwritten, !dropped)

(* A form's named records dropped in every instance of it leave the form, so
   no application reads them; the others stay (an instance's dropped record
   is read and finished as nothing). *)
let compact lp =
  let keep = Hashtbl.create 64 in
  Hashtbl.iter
    (fun _ (i : instance) ->
      let k =
        match Hashtbl.find_opt keep i.form with
        | Some k -> k
        | None ->
            let k = Array.make (Array.length i.records) false in
            Hashtbl.add keep i.form k;
            k
      in
      Array.iteri (fun p id -> if lp.record_kind.(id) <> k_dropped then k.(p) <- true) i.records)
    lp.instances;
  let pick k a = Array.of_list (List.filteri (fun p _ -> k.(p)) (Array.to_list a)) in
  Hashtbl.iter
    (fun id k ->
      if Array.exists not k then begin
        let f = Hashtbl.find lp.forms id in
        Hashtbl.replace lp.forms id { f with named = pick k f.named }
      end)
    keep;
  Hashtbl.filter_map_inplace
    (fun _ (i : instance) ->
      match Hashtbl.find_opt keep i.form with
      | Some k when Array.exists not k -> Some { i with records = pick k i.records }
      | _ -> Some i)
    lp.instances

(* The program wires and the records a plan touches, sorted, each instance
   and each shared call read once (only shared calls are shared nodes). A
   shared call contributes the records that outlive it: a record of the frame
   of a gadget called inside dies with that call. [shared] holds, per shared
   call, its wires and the records that outlive it, and [ints] counts the
   entries' words, so that the walk can drop the table (a cache) past a budget. *)
type contents_cache = { calls : (int, int array * int array) Hashtbl.t; mutable ints : int }

let new_contents_cache () = { calls = Hashtbl.create 256; ints = 0 }

let rec plan_contents lp shared (p : Layer_walk.execution_plan) =
  let wires = Hashtbl.create 64 and recs = Hashtbl.create 64 in
  let seen_inst = Hashtbl.create 64 and seen_shared = Hashtbl.create 16 in
  let rec go (p : Layer_walk.execution_plan) =
    match p with
    | Plan_empty -> ()
    | Plan_charges cs ->
        List.iter
          (fun (tag, n) ->
            let iid = Z.to_int n in
            if tag = Unit_keys.id_tag && not (Hashtbl.mem seen_inst iid) then begin
              Hashtbl.add seen_inst iid ();
              let inst = Hashtbl.find lp.instances iid in
              Array.iter (fun w -> Hashtbl.replace wires w ()) inst.wires;
              iter_ids (fun id -> if lp.record_kind.(id) <> k_dropped then Hashtbl.replace recs id ()) inst
            end
            else if tag = guard_tag then
              (* the records of a guard are read by everything under it *)
              iter_ids
                (fun id -> if lp.record_kind.(id) <> k_dropped then Hashtbl.replace recs id ())
                (Hashtbl.find lp.instances iid))
          cs
    | Plan_seq (a, b) | Plan_envelope (a, b) ->
        go a;
        go b
    | Plan_repeat (_, b) -> go b
    | Plan_shared (id, b) when not (Hashtbl.mem seen_shared id) ->
        Hashtbl.add seen_shared id ();
        let w, r = shared_contents lp shared id b in
        Array.iter (fun x -> Hashtbl.replace wires x ()) w;
        Array.iter (fun x -> Hashtbl.replace recs x ()) r
    | Plan_shared _ -> ()
    | Plan_parallel _ | Plan_parallel_repeat _ ->
        fail "parallel plans are composed by their dependencies, not declared"
  in
  go p;
  (* A body that touches a program cell moves Program_all's marks (its writes
     raise them, its writes wait for them): Program_all is one of its records,
     so a skipped cycle shifts it and a memoized result restores it. *)
  if
    lp.program_all >= 0
    && lp.record_kind.(lp.program_all) <> k_dropped
    && Hashtbl.fold (fun id () b -> b || program_cell lp id) recs false
  then Hashtbl.replace recs lp.program_all ();
  let sorted t =
    let a = Array.of_seq (Hashtbl.to_seq_keys t) in
    Array.sort Int.compare a;
    a
  in
  (sorted wires, sorted recs)

and shared_contents lp shared id b =
  match Hashtbl.find_opt shared.calls id with
  | Some s -> s
  | None ->
      let w, r = plan_contents lp shared b in
      (* a cell of a relocated loop's frame lives to the end of its trip, past the call *)
      let outlive =
        List.filter
          (fun x ->
            let s = lp.record_scope.(x) in
            s < 0 || Hashtbl.mem lp.loops s)
          (Array.to_list r)
      in
      if List.exists (fun x -> lp.record_kind.(x) <> k_marks) outlive then
        fail "a range outside a gadget's frame";
      let s = (w, Array.of_list outlive) in
      Hashtbl.add shared.calls id s;
      shared.ints <- shared.ints + Array.length w + Array.length (snd s);
      s

(* The frames a call opens: those of the records its body's own units touch
   (a record of a gadget's frame is touched only by units of its calls). *)
let body_scopes lp inst_scopes (p : Layer_walk.execution_plan) =
  let of_inst iid =
    match Hashtbl.find_opt inst_scopes iid with
    | Some l -> l
    | None ->
        let l = ref [] in
        iter_ids
          (fun id ->
            let s = lp.record_scope.(id) in
            if s >= 0 && (not (Hashtbl.mem lp.loops s)) && not (List.mem s !l) then l := s :: !l)
          (Hashtbl.find lp.instances iid);
        Hashtbl.add inst_scopes iid !l;
        !l
  in
  let rec go acc (p : Layer_walk.execution_plan) =
    match p with
    | Plan_empty | Plan_shared _ -> acc
    | Plan_charges cs ->
        List.fold_left
          (fun acc (tag, n) ->
            if tag <> Unit_keys.id_tag && tag <> guard_tag then acc
            else
              List.fold_left
                (fun acc s -> if List.mem s acc then acc else s :: acc)
                acc
                (of_inst (Z.to_int n)))
          acc cs
    | Plan_seq (a, b) | Plan_envelope (a, b) -> go (go acc a) b
    | Plan_repeat (_, b) -> go acc b
    | Plan_parallel _ | Plan_parallel_repeat _ ->
        fail "parallel plans are composed by their dependencies, not declared"
  in
  let l = go [] p in
  if List.length l > 1 then fail "a call's body touches the frames of two gadgets";
  l

(* A gadget that calls itself, walked through its calls.

   A call starts its gadget's frame afresh ([enter_scope]), also a call the
   gadget makes of itself, at any depth below it: the marks the outer call's
   units left on the frame's records are gone once that call is walked (a
   call found again in the memo leaves the frame as it is; which calls are
   found again is not known before the walk). A unit of the outer call that
   comes after such a call and takes a mark of a record from a unit of the
   outer call that came before it would not wait for that unit: a dependency
   of one run of the gadget's statements would be dropped.

   [check_frames] refuses a plan in which that can happen. For every call C
   of the plan whose own units use records of a frame F and which holds, at
   any depth, a call that starts F afresh, it follows C's plan in the order
   of the walk and shows:
     no two uses by C's own units of one record of F (one identity, or two
     runs of one register that meet), of which at least one writes it, lie
     on the two sides of a call that starts F afresh; no read of the bits of
     a band lies after such a call with a write of them before it; and no
     guard of C on a record of F that C wrote has such a call under it or
     between that write and itself.
   Nothing else of a frame makes a unit wait: a read waits for the record's
   write mark, a write for its access mark, a read of a band for the writes
   of its bits, and a unit under a guard for the write marks of the guard's
   records (the marks the lagging-wire rule reads beside them only delay).
   So every mark a unit of C waits for on account of an earlier unit of C
   was raised after the last fresh start before that unit and is there when
   the unit is walked: C's own uses are ordered as with a frame kept over
   the calls inside. What else the frame holds after such a call, that
   call's records of the same names, only adds dependencies (Lean:
   valid_of_rename).

   A use is what the walker's marks make of it: a run of records is written
   when any record of it is, and two runs meet when their ranges do, so a
   plan can be refused for two records that the walker names as one run. A
   call inside counts as starting the frame afresh whether or not the walk
   would find it again in the memo. A loop's body is followed three times (a
   use in one trip, a call in a later one, the other use after that). Records
   that order nothing ([drop_inert]) are no uses: no unit writes a dropped
   record, no read meets a dropped band write and no write a dropped band
   read. *)
