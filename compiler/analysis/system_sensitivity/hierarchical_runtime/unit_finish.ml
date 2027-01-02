(* The longest path: what a unit leaves on the state. *)

open Gap_floor
open Unit_forms

(* The finishes of a scheduled unit, from those of its form's records. *)
let of_schedule (f : form) ~exits ~writes ~accesses ~latest ~lifetime =
  let of_run finish cells = Array.fold_left (fun last c -> imax last finish.(c)) min_int cells in
  {
    exits;
    record_writes = Array.map (fun c -> writes.(c)) f.named;
    record_accesses = Array.map (fun c -> accesses.(c)) f.named;
    run_writes = Array.map (of_run writes) f.runs;
    run_accesses = Array.map (of_run accesses) f.runs;
    latest;
    lifetime;
  }

(* min_int, for a record the unit does not reach, stays as it is. *)
let later d t = if t = min_int then min_int else t + d

let shift d r =
  {
    exits = Array.map (fun t -> t + d) r.exits;
    record_writes = Array.map (later d) r.record_writes;
    record_accesses = Array.map (later d) r.record_accesses;
    run_writes = Array.map (later d) r.run_writes;
    run_accesses = Array.map (later d) r.run_accesses;
    latest = r.latest + d;
    lifetime = r.lifetime;
  }

(* Puts the finishes [r] of [unit], [d] later, on the state: [record_finish] of
   each record, with the writes of Program_all (one per program record written)
   raised once, to their latest. *)
let apply lp st (unit : instance) ~later:d r =
  if r.lifetime > 0 then add_counts st [ (local_wire_key, r.lifetime) ];
  for k = 0 to Array.length unit.wires - 1 do
    set_ready st unit.wires.(k) (r.exits.(k) + d)
  done;
  let program_write = ref min_int in
  for i = 0 to Array.length unit.records - 1 do
    let access = r.record_accesses.(i) in
    if access <> min_int then begin
      let id = unit.records.(i) and write = later d r.record_writes.(i) in
      if lp.record_kind.(id) = k_marks then begin
        raise_marks lp st id write (access + d);
        if lp.program_all >= 0 && write > !program_write && program_cell lp id then program_write := write
      end
      else record_finish lp st id write (access + d)
    end
  done;
  if !program_write <> min_int then raise_marks lp st lp.program_all !program_write 0;
  for i = 0 to Array.length unit.runs - 1 do
    let access = r.run_accesses.(i) in
    if access <> min_int then record_finish lp st unit.runs.(i) (later d r.run_writes.(i)) (access + d)
  done;
  st.makespan <- imax st.makespan (r.latest + d)
