(* The longest path, a plan: the records that order nothing, and the frames of its calls. *)

open Gap_floor
open Unit_forms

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

(* The frames a call opens: those of the records its body's own units touch
   (a record of a gadget's frame is touched only by units of its calls). *)
let body_scopes lp inst_scopes (p : Walk_costs.execution_plan) =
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
  let rec go acc (p : Walk_costs.execution_plan) =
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
