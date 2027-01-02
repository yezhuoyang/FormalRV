(* The longest path: what one unit sees as it starts, relative to its base, and the key under which a unit that saw
   the same is found again.

   The key of a unit: its wires relative to the base, then (named record or run, write mark, access mark) for each
   record marked above [local], then [local] when a guard sets it.  On a hit nothing is stored: the entry ticks, the
   raised marks and the key are computed where they are used, over buffers 0 to 3 (the marks).  So an entry is used
   before the next one is read. *)

open Gap_floor
open Unit_forms
open Walk_buffers

type t = {
  wires : int array;
  records : int; (* the named records of the unit, and its runs: the used cells of the marks *)
  runs : int;
  record_writes : int array; (* the latest write and access of each record and run *)
  record_accesses : int array;
  run_writes : int array;
  run_accesses : int array;
  all_programs : int; (* the position of Program_all among the records, or -1 *)
  frontier : int array;
  guards : int; (* the latest write of the records of the guards around, or min_int *)
  lagging : int; (* the floor of the lagging wires, or min_int *)
  base : int;
  translatable : bool; (* the unit's schedule from [base] is the translate of the one from 0 *)
  local : int; (* the ready tick of fresh ancillas and local records; no mark below it binds *)
  guarded : bool; (* [local] is the guards' *)
}

(* ---- the marks of the records ---- *)

(* The marks of the records [ids] into [writes] and [accesses]. [all]: the
   access mark of Program_all, which every program cell's write waits for
   ([amark_of]), read once for the unit. *)
let read_marks lp st ~all ids ~writes ~accesses =
  let read i id =
    match lp.record_kind.(id) with
    | 0 ->
        if live lp st id then begin
          writes.(i) <- st.wmark.(id);
          let x = st.amark.(id) in
          accesses.(i) <- (if all = min_int then x else if program_cell lp id then imax x all else x)
        end
        else begin
          (* a cell of a frame not yet entered has no marks of its own, but a
             program cell's write still waits for Program_all's accesses *)
          writes.(i) <- 0;
          accesses.(i) <- (if all <> min_int && program_cell lp id then imax 0 all else 0)
        end
    | 1 ->
        let key, lo, hi = range_of lp id in
        let w, _ = range_max (range_map st key) lo hi in
        writes.(i) <- w;
        accesses.(i) <- w
    | 3 ->
        let key, lo, hi = range_of lp id in
        let w, x = range_max (range_map st key) lo hi in
        writes.(i) <- w;
        accesses.(i) <- x
    | _ ->
        writes.(i) <- 0;
        accesses.(i) <- 0
  in
  for i = 0 to Array.length ids - 1 do
    read i ids.(i)
  done

let position_of_all lp records =
  if lp.program_all < 0 then -1
  else begin
    let found = ref (-1) in
    Array.iteri (fun i id -> if id = lp.program_all then found := i) records;
    !found
  end

(* ---- the entry ticks ---- *)

(* A wire's ready tick under the guards around. *)
let ready_at e i =
  let w = e.wires.(i) in
  let t = if w < Array.length e.frontier then e.frontier.(w) else 0 in
  if t < e.guards then e.guards else t

let entry_at e i = imax (ready_at e i) e.lagging

(* Lagging wires: when the entries split around a gap wider than the unit's
   alone length [alone], the wires below the highest such gap start at the
   lowest entry above it minus [alone]. Their chains then finish by that entry
   and bind no event on the other wires; a later start only delays. A window's
   idle zone register thus joins its unit's relative frontier. The lagging wire
   leaves the unit later than its events need, so a later unit on that wire
   alone can be delayed: an over-approximation, which depends on how the stage
   is cut into units (a unit's length is the gap that counts). With `walk
   marks` the record marks are reference points as the wires are. *)
let lagging_floor lp e ~alone =
  let wires = Array.length e.wires in
  let marks = lp.marks_key && wires > 0 in
  let each see =
    for i = 0 to wires - 1 do
      see (ready_at e i)
    done;
    if marks then begin
      for i = 0 to e.records - 1 do
        see e.record_writes.(i);
        see e.record_accesses.(i)
      done;
      for i = 0 to e.runs - 1 do
        see e.run_writes.(i);
        see e.run_accesses.(i)
      done
    end
  in
  let lo = ref max_int and hi = ref min_int in
  each (fun t ->
      if t < !lo then lo := t;
      if t > !hi then hi := t);
  let n = if marks then wires + (2 * e.records) + (2 * e.runs) else wires in
  Option.value ~default:min_int (gap_floor_of ~n ~lo:!lo ~hi:!hi alone each)

(* The earliest entry; a unit on no program wire is placed by its records'
   latest access. *)
let base_of e =
  let wires = Array.length e.wires in
  if wires > 0 then begin
    let earliest = ref max_int in
    for i = 0 to wires - 1 do
      let t = entry_at e i in
      if t < !earliest then earliest := t
    done;
    !earliest
  end
  else begin
    let latest = ref 0 in
    for i = 0 to e.records - 1 do
      if e.record_accesses.(i) > !latest then latest := e.record_accesses.(i)
    done;
    for i = 0 to e.runs - 1 do
      if e.run_accesses.(i) > !latest then latest := e.run_accesses.(i)
    done;
    imax !latest e.guards
  end

(* The entry of [unit], whose alone length is [alone], under guards last
   written at [guards].

   Once every program wire is ready at or after [alone], the unit's fresh
   ancillas and local records are ready at base - [alone] and every mark below
   that is raised to it: their chains finish by base and bind nothing they
   would not bind from tick 0 (a later start only delays), and the schedule is
   the translate of the one at the relative entry. The raised marks are [imax w
   local] and, for an access mark at or below [local], [local]; a mark above it
   keys the unit. Under a guard written later than that, the fresh wires and
   the events on no wire wait for the guard, which then keys the unit too. *)
let read lp st ~guards ~alone (unit : instance) =
  let records = Array.length unit.records and runs = Array.length unit.runs in
  let record_writes = buffer 0 records and record_accesses = buffer 1 records in
  let run_writes = buffer 2 runs and run_accesses = buffer 3 runs in
  let all = if lp.program_all < 0 then min_int else own_amark lp st lp.program_all in
  read_marks lp st ~all unit.records ~writes:record_writes ~accesses:record_accesses;
  read_marks lp st ~all unit.runs ~writes:run_writes ~accesses:run_accesses;
  let e =
    {
      wires = unit.wires;
      records;
      runs;
      record_writes;
      record_accesses;
      run_writes;
      run_accesses;
      all_programs = position_of_all lp unit.records;
      frontier = st.frontier;
      guards;
      lagging = min_int;
      base = 0;
      translatable = false;
      local = 0;
      guarded = false;
    }
  in
  let e = { e with lagging = lagging_floor lp e ~alone } in
  let base = base_of e in
  let translatable = base >= alone in
  let local = if translatable then base - alone else 0 in
  let guarded = guards > local in
  { e with base; translatable; local = (if guarded then guards else local); guarded }

(* ---- the key ---- *)

(* The access mark that keys a record. A program cell's write raises
   Program_all's write mark alone (its access mark is the wide parities'), so
   Program_all keys the unit by the later of its two marks; every other
   record's write mark is at most its access mark. *)
let keyed_access e i =
  let x = e.record_accesses.(i) in
  if i = e.all_programs then imax x e.record_writes.(i) else x

(* [see name write access] for each record and run marked above [local]. *)
let iter_marked e see =
  let local = e.local and base = e.base in
  for i = 0 to e.records - 1 do
    let x = keyed_access e i in
    if x > local then see i (imax e.record_writes.(i) local - base) (x - base)
  done;
  for i = 0 to e.runs - 1 do
    let x = e.run_accesses.(i) in
    if x > local then see (e.records + i) (imax e.run_writes.(i) local - base) (x - base)
  done

let key_length e =
  let marked = ref 0 in
  iter_marked e (fun _ _ _ -> incr marked);
  Array.length e.wires + (3 * !marked) + if e.guarded then 1 else 0

(* The hash of the unit's form and key. *)
let key_hash e ~form =
  let h = ref form in
  let mix v = h := !h * 1000003 lxor v in
  for i = 0 to Array.length e.wires - 1 do
    mix (entry_at e i - e.base)
  done;
  iter_marked e (fun name write access ->
      mix name;
      mix write;
      mix access);
  if e.guarded then mix (e.local - e.base);
  !h land max_int

(* Whether [key], of a unit of the same form, is this one's. *)
let key_equal e ~length (key : int array) =
  Array.length key = length
  && begin
       let wires = Array.length e.wires in
       let same = ref true and i = ref 0 in
       while !same && !i < wires do
         if key.(!i) <> entry_at e !i - e.base then same := false;
         incr i
       done;
       let next = ref wires in
       if !same then
         iter_marked e (fun name write access ->
             let j = !next in
             if key.(j) <> name || key.(j + 1) <> write || key.(j + 2) <> access then same := false;
             next := j + 3);
       !same && ((not e.guarded) || key.(length - 1) = e.local - e.base)
     end

let key e ~length =
  let key = Array.make length 0 in
  for i = 0 to Array.length e.wires - 1 do
    key.(i) <- entry_at e i - e.base
  done;
  let next = ref (Array.length e.wires) in
  iter_marked e (fun name write access ->
      let j = !next in
      key.(j) <- name;
      key.(j + 1) <- write;
      key.(j + 2) <- access;
      next := j + 3);
  if e.guarded then key.(length - 1) <- e.local - e.base;
  key

(* ---- exact arrays, for a unit that is scheduled ---- *)

let entry_ticks e = Array.init (Array.length e.wires) (entry_at e)

(* The marks, raised to [local], of every record of the unit's form. *)
let seeds e (f : form) =
  let writes = Array.make f.nrecords e.local and accesses = Array.make f.nrecords e.local in
  Array.iteri
    (fun i c ->
      writes.(c) <- imax e.record_writes.(i) e.local;
      accesses.(c) <- imax e.record_accesses.(i) e.local)
    f.named;
  Array.iteri
    (fun i cells ->
      let write = imax e.run_writes.(i) e.local and access = imax e.run_accesses.(i) e.local in
      Array.iter
        (fun c ->
          writes.(c) <- write;
          accesses.(c) <- access)
        cells)
    f.runs;
  (writes, accesses)
