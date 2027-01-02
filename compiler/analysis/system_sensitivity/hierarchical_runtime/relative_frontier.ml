(* The longest path: the frontier of a loop body or a shared call relative to its smallest entry, the key under which
   its result is found again.

   The key: the wires relative to the base, then (record, write mark, access mark) for each record marked above the
   floor, then the floor of the guards around when it is above that floor.  It is computed in buffers 4 and 5 (the
   records' marks) and compared in place; [build] makes it, for a table that stores it. *)

open Gap_floor
open Unit_forms
open Walk_buffers

(* [equal] and [build] read the current state and buffers, so they are used before the walk goes on. *)
type t = {
  base : int;
  hash : int;
  equal : int array -> bool; (* with a stored key *)
  build : unit -> int array;
}

(* Under guards every wire of the body is ready no earlier than their latest write: each is first used by an event that
   waits for it. *)
let raise_to_guards st ~guard_floor wires =
  if guard_floor > min_int then
    for i = 0 to Array.length wires - 1 do
      let w = wires.(i) in
      if ready st w < guard_floor then set_ready st w guard_floor
    done

(* A wire lagging the body's latest wire by more than [lag] is raised to that distance.  Raising ready ticks and marks
   only delays (the result stays a valid certificate); it makes the relative frontier periodic for bodies whose wires
   advance at different rates. *)
let raise_lagging lp st wires recs =
  let lag = (4 * lp.d_max) + 1 in
  let top = ref min_int in
  for i = 0 to Array.length wires - 1 do
    top := imax !top (ready st wires.(i))
  done;
  (* `walk marks`: the latest mark of the body's records counts as its latest tick *)
  if lp.marks_key && !top > min_int then
    for i = 0 to Array.length recs - 1 do
      let w, x = marks_of lp st recs.(i) in
      top := imax !top (imax w x)
    done;
  let top = !top in
  if top > min_int then
    for i = 0 to Array.length wires - 1 do
      let w = wires.(i) in
      if ready st w < top - lag then set_ready st w (top - lag)
    done

(* the smallest entry of the wires; for a body without wires the latest access of its records *)
let base_of lp st wires recs : int =
  let base = ref max_int in
  for i = 0 to Array.length wires - 1 do
    base := imin !base (ready st wires.(i))
  done;
  if !base <> max_int then !base
  else begin
    let latest = ref 0 in
    for i = 0 to Array.length recs - 1 do
      latest := imax !latest (snd (marks_of lp st recs.(i)))
    done;
    !latest
  end

(* Every mark of the records below [floor] raised to it, and the marks of each record read into [mw] (writes) and [mx]
   (accesses); the number of records marked above the floor. *)
let read_marks lp st ~floor recs ~mw ~mx : int =
  let nr = Array.length recs in
  for i = 0 to nr - 1 do
    let id = recs.(i) in
    let kind = lp.record_kind.(id) in
    if kind = k_marks then raise_marks lp st id floor floor
    else if kind = k_band_read || kind = k_run then range_raise lp st id floor floor
  done;
  let marked = ref 0 in
  for i = 0 to nr - 1 do
    let id = recs.(i) in
    (if lp.record_kind.(id) = k_marks then (
       mw.(i) <- wmark_of lp st id;
       mx.(i) <- amark_of lp st id)
     else
       let w, x = marks_of lp st id in
       mw.(i) <- w;
       mx.(i) <- x);
    (* Program_all keys by the later of its marks, as in a unit's key (Unit_entry.keyed_access) *)
    if id = lp.program_all then mx.(i) <- imax mx.(i) mw.(i);
    if mx.(i) > floor then incr marked
  done;
  !marked

let of_body lp st ~guard_floor wires recs : t =
  raise_to_guards st ~guard_floor wires;
  raise_lagging lp st wires recs;
  let base = base_of lp st wires recs in
  let floor = base - lp.d_max - 1 in
  let nw = Array.length wires and nr = Array.length recs in
  let mw = buffer 4 nr and mx = buffer 5 nr in
  let marked = read_marks lp st ~floor recs ~mw ~mx in
  (* A guard written above the floor can bind a fresh wire of a unit inside (ready no earlier than its unit's first wire
     less its alone length): it keys the body, after its records. *)
  let guarded = guard_floor > floor in
  let length = nw + (3 * marked) + if guarded then 1 else 0 in
  let hash =
    let h = ref 17 in
    let mix v = h := !h * 1000003 lxor v in
    for i = 0 to nw - 1 do
      mix (ready st wires.(i) - base)
    done;
    for i = 0 to nr - 1 do
      if mx.(i) > floor then begin
        mix i;
        mix (mw.(i) - base);
        mix (mx.(i) - base)
      end
    done;
    if guarded then mix (guard_floor - base);
    !h land max_int
  in
  let equal (k : int array) =
    Array.length k = length
    && begin
         let ok = ref true and i = ref 0 in
         while !ok && !i < nw do
           if k.(!i) <> ready st wires.(!i) - base then ok := false;
           incr i
         done;
         let j = ref nw and r = ref 0 in
         while !ok && !r < nr do
           let x = mx.(!r) in
           if x > floor then begin
             let jj = !j in
             if k.(jj) <> !r || k.(jj + 1) <> mw.(!r) - base || k.(jj + 2) <> x - base then ok := false;
             j := jj + 3
           end;
           incr r
         done;
         !ok && ((not guarded) || k.(length - 1) = guard_floor - base)
       end
  in
  let build () =
    fresh length (fun k ->
        for i = 0 to nw - 1 do
          k.(i) <- ready st wires.(i) - base
        done;
        let j = ref nw in
        for i = 0 to nr - 1 do
          if mx.(i) > floor then begin
            let jj = !j in
            k.(jj) <- i;
            k.(jj + 1) <- mw.(i) - base;
            k.(jj + 2) <- mx.(i) - base;
            j := jj + 3
          end
        done;
        if guarded then k.(length - 1) <- guard_floor - base)
  in
  { base; hash; equal; build }

(* The wires and the marks of the records move by [d], each range once. *)
let shift lp st wires recs (d : int) : unit =
  Array.iter (fun w -> set_ready st w (ready st w + d)) wires;
  let ranges = Hashtbl.create 8 in
  let shift_record id =
    if lp.record_kind.(id) = k_marks then (
      st.wmark.(id) <- st.wmark.(id) + d;
      st.amark.(id) <- st.amark.(id) + d)
    else
      let key, lo, hi = range_of lp id in
      Hashtbl.replace ranges key ((lo, hi) :: Option.value ~default:[] (Hashtbl.find_opt ranges key))
  in
  Array.iter shift_record recs;
  let join acc (lo, hi) =
    match acc with (a, b) :: rest when lo <= b -> (a, imax b hi) :: rest | _ -> (lo, hi) :: acc
  in
  let shift_pieces m (lo, hi) = range_remap m lo hi (Option.map (fun (w, x) -> (w + d, x + d))) in
  Hashtbl.iter
    (fun key pieces ->
      List.iter (shift_pieces (range_map st key)) (List.fold_left join [] (List.sort compare pieces)))
    ranges
