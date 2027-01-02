(* The longest path: one unit instance applied to the state, by its schedule or by the finishes of a unit of the same
   form that saw the same. *)

open Unit_forms

(* The memo is a cache: past this many entries it starts again. *)
let memo_cap = 250_000

(* Schedules (or checks) the unit that sees [e], and its finishes. *)
let scheduled lp (f : form) (e : Unit_entry.t) ~key =
  let entry = Unit_entry.entry_ticks e in
  let seed_w, seed_a = Unit_entry.seeds e f in
  let seen = if e.translatable then key else Array.concat [ entry; seed_w; seed_a; [| -1 |] ] in
  let certificate = Unit_certificates.key_of f seen in
  let base = if e.translatable then e.base else 0 in
  let given = Unit_certificates.given lp f certificate ~base in
  let starts, exits, writes, accesses, latest, lifetime =
    Unit_schedule.schedule ~local:e.local f ~entry ~seed_w ~seed_a ~given
  in
  Unit_certificates.store lp certificate ~base starts;
  Unit_finish.of_schedule f ~exits ~writes ~accesses ~latest ~lifetime

(* [floor]: the latest write of the records of the guards the unit is under
   (min_int under none): no event of the unit starts before it. *)
let apply ?(floor = min_int) lp (st : state) id =
  lp.applied <- lp.applied + 1;
  if lp.applied land 63 = 0 then Walk_progress.report lp;
  let unit =
    match Hashtbl.find_opt lp.instances id with Some i -> i | None -> Gap_floor.fail "unknown instance"
  in
  let form = unit.form in
  let f = Hashtbl.find lp.forms form in
  add_counts st f.service_counts;
  let e = Unit_entry.read lp st ~guards:floor ~alone:(Unit_schedule.alone lp form) unit in
  let length = Unit_entry.key_length e in
  if not e.translatable then Unit_finish.apply lp st unit ~later:0 (scheduled lp f e ~key:[||])
  else
    let hash = Unit_entry.key_hash e ~form in
    match Unit_memo.find lp.memo hash form (Unit_entry.key_equal e ~length) with
    | Some finishes ->
        lp.memo_hits <- lp.memo_hits + 1;
        Unit_finish.apply lp st unit ~later:e.base finishes
    | None ->
        let key = Unit_entry.key e ~length in
        let finishes = scheduled lp f e ~key in
        if Unit_memo.length lp.memo >= memo_cap then Unit_memo.reset lp.memo;
        Unit_memo.add lp.memo hash form key (Unit_finish.shift (-e.base) finishes);
        Unit_finish.apply lp st unit ~later:0 finishes
