(* The longest path: the runtime guards around what is being walked.

   A unit cut out from under a runtime guard is under the guard's records in the plan (an envelope whose first part is a
   [guard_tag] charge naming a unit whose records are the guard's).  Every event of such a unit reads those records, as
   it does when the guarded statements are one run: it starts no earlier than their latest write (the floor of the unit:
   its wires, its fresh wires and its events on no wire are ready no earlier), and the records' access marks are raised
   to the latest finish under the guard.  A unit that writes a record of a guard it is under is refused: its later events
   would have to wait for that write. *)

open Gap_floor
open Unit_forms

type t = {
  lp : Unit_forms.t;
  st : state;
  mutable around : int array list (* the records of each, innermost first *);
}

let create lp st = { lp; st; around = [] }

(* The latest write of any record of the guards around: the floor of every unit under them. *)
let floor (g : t) : int =
  let latest m records = Array.fold_left (fun m id -> imax m (fst (marks_of g.lp g.st id))) m records in
  List.fold_left latest min_int g.around

let is_guard charges = List.exists (fun (tag, _) -> tag = guard_tag) charges

(* the records that the guards of a plan's charges read, those that order nothing left out *)
let records lp charges : int array =
  let of_charge (tag, n) =
    if tag <> guard_tag then []
    else
      let ids = ref [] in
      Plan_records.iter_ids
        (fun id -> if lp.record_kind.(id) <> k_dropped then ids := id :: !ids)
        (Hashtbl.find lp.instances (Z.to_int n));
      !ids
  in
  Array.of_list (List.concat_map of_charge charges)

(* [walk] under the guards of [charges]: every event of it reads their records. *)
let under (g : t) charges (walk : unit -> unit) : unit =
  let records = records g.lp charges and outer = g.st.makespan in
  g.st.makespan <- 0;
  g.around <- records :: g.around;
  walk ();
  g.around <- List.tl g.around;
  let finish = g.st.makespan in
  let read id =
    let kind = g.lp.record_kind.(id) in
    if kind = k_marks then raise_marks g.lp g.st id 0 finish
    else if kind = k_run then range_raise g.lp g.st id 0 finish
  in
  if finish > 0 then Array.iter read records;
  g.st.makespan <- imax outer finish

(* What ran under guards whose latest write was [before] wrote none of their records. *)
let check_unwritten (g : t) (before : int) : unit =
  if g.around <> [] && floor g > before then fail "a unit under a guard writes a record the guard reads"
