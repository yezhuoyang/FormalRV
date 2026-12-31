(* Regressions of the longest-path checker: what a stage's runtime must respect, and what may not pass.  Each case names
   the Lean statement it mirrors (FormalRV/Resource/Runtime).  This module holds what the case files share; each of them
   ends with `finish`. *)

let failures = ref 0

let check name cond =
  if not cond then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let refuses name f =
  match f () with
  | _ ->
      incr failures;
      Printf.printf "FAIL %s: accepted\n%!" name
  | exception Invalid_argument _ -> ()

let ev ?(reads = [||]) ?(writes = [||]) gate quantum : Prog_events.event =
  { gate; quantum; reads; writes; service = 0 }

(* A stage of units: each unit is (events, durations); the plan runs them in
   order. Returns the longest path. *)
let unit lp ?(is_local = fun _ -> false) ?record_id events durations =
  Unit_forms.register ?record_id lp ~label:"u" ~durations:(Array.of_list durations) ~is_local
    (Array.of_list events)

let charge iid = Walk_costs.Plan_charges [ (Unit_keys.id_tag, Z.of_int iid) ]

let seq = function
  | [] -> Walk_costs.Plan_empty
  | p :: ps -> List.fold_left (fun a b -> Walk_costs.Plan_seq (a, b)) p ps

let path lp plan = fst (Longest_path.run lp plan)

let finish name =
  if !failures > 0 then (
    Printf.printf "%d %s case(s) failed\n" !failures name;
    exit 1)
  else Printf.printf "%s cases: all passed\n" name
