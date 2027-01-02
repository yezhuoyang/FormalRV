(* The restarts of a plan that finds a unit too large (Stage_plan.with_decomposition), and the names of source
   records at the PPM layer (Qppm_records.cell). *)

open Runtime_checks

(* A planner that finds each of [too_large] too large, one after the other, and then plans. The settings of each
   attempt, in order, and the answer. *)
let plan ~max_split too_large =
  let left = ref too_large and attempts = ref [] in
  let attempt ~decompose ~split =
    attempts := (decompose, split) :: !attempts;
    match !left with
    | [] -> "planned"
    | label :: rest ->
        left := rest;
        raise (Unit_keys.Unit_too_large label)
  in
  let answer =
    match Stage_plan.with_decomposition ~settings:(ref ([], [])) ~max_split attempt with
    | plan, decomposed -> Ok (plan, decomposed)
    | exception Invalid_argument _ -> Error "refused"
    | exception Unit_keys.Unit_too_large label -> Error label
  in
  (List.rev !attempts, answer)

let restarts () =
  let run = Unit_keys.run_label "f" 3 in
  check "every unit fits: one attempt" (plan ~max_split:0 [] = ([ ([], []) ], Ok ("planned", [])));
  check "gadgets too large become their loops and calls"
    (plan ~max_split:0 [ "g"; "h" ]
    = ([ ([], []); ([ "g" ], []); ([ "h"; "g" ], []) ], Ok ("planned", [ "g"; "h" ])));
  check "a gadget too large again is not tried again" (snd (plan ~max_split:0 [ "g"; "g" ]) = Error "g");
  check "a run too large walks one more loop level each time"
    (plan ~max_split:2 [ run; run ]
    = ([ ([], []); ([], [ ("f", 1) ]); ([], [ ("f", 2) ]) ], Ok ("planned", [])));
  check "a run past the last level is refused" (snd (plan ~max_split:2 [ run; run; run ]) = Error "refused");
  check "a layer without levels refuses a run" (snd (plan ~max_split:0 [ run ]) = Error "refused")

let source_records () =
  let cell ~settled origin =
    Qppm_records.cell (Event_index.cell_table ()) (Event_services.source_record ~settled origin 7)
  in
  let names = List.map (fun (settled, origin) -> cell ~settled origin) in
  let all = names [ (false, false); (true, false); (false, true); (true, true) ] in
  check "raw or settled, outcome or origin: four names of index 7"
    (List.length (List.sort_uniq compare all) = 4
    && List.for_all (function Some (_, form) -> form = ([], 7) | None -> false) all);
  check "a record of a call frame is no source cell" (Qppm_records.cell (Event_index.cell_table ()) 2 = None)

let () =
  restarts ();
  source_records ();
  finish "stage plan"
