(* Evidence classification of retained receipts, not a circuit or timing checker.
   In particular, re-reading a successful status cannot upgrade its proof scope. *)
open Formalrv_compile
open Yojson.Safe.Util

let fail message = invalid_arg ("verification scope: " ^ message)
let text s = `String s
let strings xs = `List (List.map text xs)
let field k j = member k j
let str k j = try field k j |> to_string with _ -> fail ("missing string " ^ k)
let expect k value j = if field k j <> value then fail ("unexpected " ^ k)
let nonempty k j = match field k j with
  | `List (_::_ as xs) -> xs
  | _ -> fail ("missing nonempty " ^ k)
let digest s = Digest.to_hex (Digest.string s)
let valid_md5 s = String.length s = 32 && String.for_all (function
  | '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false) s
let md5 k j = let s = str k j in
  if not (valid_md5 s) then fail ("invalid " ^ k); String.lowercase_ascii s
let rational = function
  | `String s | `Intlit s -> (try Q.of_string s with _ -> fail "invalid exact quantity")
  | `Int n -> Q.of_int n
  | _ -> fail "exact quantity must be an integer or rational string"
let runtime j =
  let n = rational (field "exact_ns" (field "runtime" j)) in
  if not (Q.is_real n) || Q.lt n Q.zero then fail "invalid runtime";
  n
let runtime_json j = Gap_attribution.quantity (runtime j)
let require_equal label a b = if a <> b then fail (label ^ " mismatch")
let require_quantity label a b = if not (Q.equal a b) then fail (label ^ " mismatch")

let artifact_pairs j = nonempty "artifacts" j |> List.map (fun a ->
  str "path" a, md5 "joined_bytes_md5" a)
let validate_artifacts ~root j =
  let pairs = artifact_pairs j in
  let seen = Hashtbl.create 8 in
  List.iter (fun (path, expected) ->
    if Hashtbl.mem seen path then fail ("duplicate artifact " ^ path);
    Hashtbl.add seen path ();
    let actual = Artifact_io.read_file (Filename.concat root path) |> digest in
    require_equal ("artifact " ^ path) actual expected) pairs;
  pairs
let require_artifact pairs path =
  match List.assoc_opt path pairs with Some h -> h | None -> fail ("missing artifact " ^ path)
let validate_expanded ~root ~path j =
  let actual = Progc.load_prog (Filename.concat root path) |> digest in
  require_equal "expanded Program" actual (md5 "expanded_program_md5" j);
  actual
let producer j = match field "producing_executable_md5" j with
  | `String _ -> `Assoc ["producing_executable_md5",text (md5 "producing_executable_md5" j);
      "identity_status",text "RECORDED_BY_PRODUCING_RUN"]
  | `Null ->
      expect "producing_identity_status" (text "LEGACY_PRODUCING_EXECUTABLE_UNRECORDED") j;
      `Assoc ["identity_status",text "LEGACY_PRODUCING_EXECUTABLE_UNRECORDED"]
  | _ -> fail "invalid producing executable identity"

let validate_scalar j =
  expect "status" (text "CONDITIONAL_CONTRACT_EVALUATED") j;
  (match field "evidence_type" j with
   | `Null | `String "conditional_cost_evaluation" -> ()
   | _ -> fail "scalar receipt cannot be promoted to checked evidence");
  ignore (runtime j); ignore (producer j)

let resource_scope =
  "Resource admission for the printed schedule: physical register bounds, compositional allocation/release identities, exclusive qubit use, machine capacities, and gadget/program upper budgets. Factory internals are the authored service contract. Conservative loop/call envelopes and all-taken guards. Does not certify quantum semantics, classical record causality/SSA, declarative protocol interfaces, lower bounds, or optimality."

let validate_resource_receipt ~stage ~listing_md5 ~inputs_md5 ~machine_md5 vm =
  expect "status" (text "PINNED_RESOURCE_VALIDATED_SCHEDULE") stage;
  expect "status" (text "RESOURCE_VALIDATED") vm;
  expect "mode" (text "resource-only-upper-bound") vm;
  expect "full_resource_validation" (`Bool true) vm;
  expect "scope" (text resource_scope) vm;
  List.iter (fun k -> match field k vm with `Null | `Bool false -> ()
    | _ -> fail ("unsupported System claim " ^ k))
    ["protocol_verified";"quantum_semantics_verified";"fault_tolerance_verified"];
  let p = field "provenance" vm in
  require_equal "System listing" listing_md5 (md5 "listing_md5" p);
  require_equal "pinned System listing" listing_md5 (md5 "listing_md5" stage);
  require_equal "System inputs" inputs_md5 (md5 "inputs_md5" p);
  require_equal "System machine" machine_md5 (md5 "machine_md5" p);
  require_equal "System machine receipt" machine_md5 (md5 "md5" (field "machine_input" vm));
  require_quantity "System runtime" (runtime stage) (rational (field "runtime_upper_bound_ns" vm));
  List.iter (fun k -> expect k (`Bool false) p) ["bounds_only";"loc_count_only"];
  ignore (str "vm_source_sha1" p); ignore (str "vm_symsum_sha1" p);
  (match field "require_specs" p with `Bool _ -> () | _ -> fail "missing System spec mode")

let checked_scope =
  "One complete source-program attempt. Feasible serial composition of independently checked source macro DAGs; not an optimal schedule, physical resource admission, Lean timing proof, or expected factoring runtime."

let validate_checked_identity ~root ~source_path ~input_path ~hierarchy_paper logical =
  expect "schema" (text "checked-logical-schedule-v1") logical;
  ignore (md5 "producing_executable_md5" logical);
  let pairs = validate_artifacts ~root logical in
  let previous = artifact_pairs hierarchy_paper in
  List.iter (fun path -> require_equal ("checked/hierarchy " ^ path)
    (require_artifact pairs path) (require_artifact previous path)) [source_path;input_path];
  let expanded = validate_expanded ~root ~path:source_path logical in
  (* Older CX scalar receipts omitted this digest. Do not fabricate historical
     expanded-source equality merely because the current source can be read. *)
  let expanded_comparison = match field "expanded_program_md5" hierarchy_paper with
    | `String _ -> require_equal "checked/hierarchy expanded source" expanded
        (md5 "expanded_program_md5" hierarchy_paper); "MATCHED"
    | `Null -> "HISTORICAL_HIERARCHY_EXPANDED_DIGEST_NOT_RECORDED"
    | _ -> fail "invalid hierarchy expanded identity" in
  let checked = field "cainxu" logical in
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_LOGICAL_SCHEDULE") checked;
  expect "scope" (text checked_scope) checked;
  ignore (nonempty "retained_assumptions" checked);
  ignore (nonempty "verified_checks" checked);
  ignore (nonempty "macro_certificates" checked);
  let schedule = field "schedule" checked in
  ignore (runtime schedule);
  let components = ["factory_runtime";"toffoli_service_runtime";"idle_runtime"] in
  let sum = List.fold_left (fun n k ->
    let x = rational (field "exact_ns" (field k schedule)) in
    if Q.lt x Q.zero then fail "negative checked schedule component"; Q.add n x) Q.zero components in
  require_quantity "checked schedule component closure" (runtime schedule) sum;
  List.iter (fun k -> match field k checked with `Int n when n > 0 -> ()
    | _ -> fail ("missing checked coverage " ^ k))
    ["checked_macro_specializations";"checked_inventory_transitions"];
  expanded_comparison

let timed_scope =
  "One complete source-program attempt. Feasible barrier composition of independently checked timed source-event schedules of every Toffoli-bearing macro; not an optimal schedule, physical resource admission, Lean timing proof or expected runtime over repetitions."

(* A surface-code timed logical certificate must be for the same source,
   input and specialization as the hierarchy rows it is classified beside. *)
let validate_timed ~root ~source_path ~input_path ~hierarchy_paper timed =
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_TIMED_LOGICAL_SCHEDULE") timed;
  expect "scope" (text timed_scope) timed;
  let pairs = validate_artifacts ~root timed in
  let previous = artifact_pairs hierarchy_paper in
  List.iter (fun path -> require_equal ("timed/hierarchy " ^ path)
    (require_artifact pairs path) (require_artifact previous path)) [source_path;input_path];
  let expanded = validate_expanded ~root ~path:source_path timed in
  require_equal "timed/hierarchy expanded source" expanded (md5 "expanded_program_md5" hierarchy_paper);
  let overrides j = match field "inputs_overrides" j with `Null -> `Assoc [] | o -> o in
  if overrides timed <> overrides hierarchy_paper then fail "timed/hierarchy specialization mismatch";
  List.iter (fun k -> ignore (nonempty k timed))
    ["retained_assumptions";"verified_checks";"macro_certificates";"services"];
  List.iter (fun k -> match field k timed with `Int n when n > 0 -> ()
    | _ -> fail ("missing timed coverage " ^ k))
    ["checked_macro_specializations";"checked_entry_transitions"];
  let schedule = field "schedule" timed in
  let total = runtime schedule in
  let parts = match field "runtime_by_macro" schedule with
    | `Assoc (_::_ as xs) -> List.fold_left (fun n (_,j) -> Q.add n (runtime j)) Q.zero xs
    | _ -> fail "missing timed runtime decomposition" in
  require_quantity "timed runtime closure" total parts;
  (match field "author_budget_tests" timed with
  | `Null -> ()
  | b -> (match field "all_within_budget" b with `Bool _ -> () | _ -> fail "invalid budget tests"));
  total

let ppm_refinement_scope =
  "One complete source-program attempt. The checked logical service trace (Toffoli groups, refills, inventory, macro barriers) with each group's 40-ms service replaced by the checked makespan of the installed PPM template of its Toffolis. Not an optimal PPM schedule, physical admission, Lean timing proof or expected runtime."

(* A matched refinement must embed exactly the committed logical certificate's
   service trace and be for the same source and input. *)
let validate_ppm_refinement ~root ~source_path ~input_path ~logical ppm =
  expect "schema" (text "checked-ppm-refinement-v1") ppm;
  ignore (md5 "producing_executable_md5" ppm);
  let pairs = validate_artifacts ~root ppm in
  let previous = artifact_pairs logical in
  List.iter (fun path -> require_equal ("refinement/logical " ^ path)
    (require_artifact pairs path) (require_artifact previous path)) [source_path;input_path];
  require_equal "refinement/logical expanded source" (validate_expanded ~root ~path:source_path ppm)
    (md5 "expanded_program_md5" logical);
  let refined = field "cainxu" ppm and checked = field "cainxu" logical in
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_PPM_REFINEMENT_OF_LOGICAL_TRACE") refined;
  expect "scope" (text ppm_refinement_scope) refined;
  expect "line_identical_to_production_compilation" (`Bool true) (field "installed_artifact_identity" refined);
  if field "logical_schedule" refined <> field "schedule" checked then
    fail "refinement does not embed the committed logical service trace";
  let before = field "logical_schedule" refined and after = field "ppm_refined_schedule" refined in
  List.iter (fun k -> if field k before <> field k after then fail ("refinement changed " ^ k))
    ["toffolis";"macro_calls";"factory_batches";"toffoli_groups";"final_stock"];
  require_quantity "refined factory time" (rational (field "exact_ns" (field "factory_runtime" before)))
    (rational (field "exact_ns" (field "factory_runtime" after)));
  let comparison = field "comparison" refined in
  require_quantity "refinement increment" (rational (field "exact_ns" (field "increment" comparison)))
    (Q.sub (runtime after) (runtime before));
  List.iter (fun k -> ignore (nonempty k refined)) ["retained_assumptions";"verified_checks";"templates"];
  runtime before,runtime after

(* A surface-code PPM template refinement must be for the same source, input
   and specialization as the published timed logical schedule, reproduce its
   capped runtime, and compare runs with equal Toffoli and macro-call totals. *)
let validate_surface_ppm ~root ~source_path ~input_path ~timed_paper surface =
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_PPM_TEMPLATE_REFINEMENT") surface;
  expect "line_identical_to_production_compilation" (`Bool true) (field "installed_artifact_identity" surface);
  let pairs = validate_artifacts ~root surface in
  let previous = artifact_pairs timed_paper in
  List.iter (fun path -> require_equal ("surface PPM/timed " ^ path)
    (require_artifact pairs path) (require_artifact previous path)) [source_path;input_path];
  require_equal "surface PPM/timed expanded source" (validate_expanded ~root ~path:source_path surface)
    (md5 "expanded_program_md5" timed_paper);
  let overrides j = match field "inputs_overrides" j with `Null -> `Assoc [] | o -> o in
  if overrides surface <> overrides timed_paper then fail "surface PPM/timed specialization mismatch";
  let published = runtime (field "schedule" timed_paper) in
  require_quantity "surface PPM capped logical runtime" (runtime (field "logical_with_author_caps" surface)) published;
  let baseline = field "logical_without_caps" surface and refined = field "ppm_toffoli_templates" surface in
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_TIMED_LOGICAL_SCHEDULE") baseline;
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_PPM_TEMPLATE_SCHEDULE") refined;
  List.iter (fun k -> if field k (field "schedule" baseline) <> field k (field "schedule" refined) then
    fail ("surface PPM changed " ^ k)) ["toffolis";"macro_calls"];
  let before = runtime (field "schedule" baseline) and after = runtime (field "schedule" refined) in
  let comparison = field "comparison" surface in
  require_quantity "surface PPM increment" (rational (field "exact_ns" (field "increment" comparison)))
    (Q.sub after before);
  ignore (nonempty "retained_assumptions" refined); ignore (nonempty "verified_checks" refined);
  published,before,after

(* The QEC continuation of a timed logical schedule must be for the same
   source, input and specialization, start from that schedule without the
   Toffoli-level caps, and keep its Toffoli and macro-call totals at every
   step; each step's increment is its runtime minus the previous one. *)
let qec_steps = ["ppm_toffoli_requests";"qec_protocol";"qec_machine_rounds";"qec_machine_magic_on_demand"]

let validate_qec_chain ~root ~source_path ~input_path ~timed_paper chain =
  expect "status" (text "OCAML_CHECKED_CONDITIONAL_QEC_PROGRAM_CONTINUATION") chain;
  expect "system_listing_compiles_this_qec" (`Bool true) chain;
  let pairs = validate_artifacts ~root chain in
  let previous = artifact_pairs timed_paper in
  List.iter (fun path -> require_equal ("QEC chain/timed " ^ path)
    (require_artifact pairs path) (require_artifact previous path)) [source_path;input_path];
  require_equal "QEC chain/timed expanded source" (validate_expanded ~root ~path:source_path chain)
    (md5 "expanded_program_md5" timed_paper);
  let overrides j = match field "inputs_overrides" j with `Null -> `Assoc [] | o -> o in
  if overrides chain <> overrides timed_paper then fail "QEC chain/timed specialization mismatch";
  let qec_md5 = md5 "qec_md5" chain in
  (match field "artifacts" chain with
  | `List artifacts -> if not (List.exists (fun a -> field "joined_bytes_md5" a = text qec_md5) artifacts) then
      fail "QEC chain artifact is not among its fingerprints"
  | _ -> fail "QEC chain artifacts");
  let baseline = field "schedule" (field "logical_without_caps" chain) in
  if Q.gt (runtime baseline) (runtime (field "schedule" timed_paper)) then
    fail "QEC chain baseline exceeds the published logical schedule";
  let steps = field "steps" chain in
  let on_program = field "schedule" (field "logical_on_qec_program" chain) in
  if field "toffolis" on_program <> field "toffolis" baseline then fail "QEC composition changed toffolis";
  let units = field "units" on_program in
  let _ = List.fold_left (fun before key ->
    let step = field key steps in
    let schedule = field "schedule" step in
    if field "toffolis" schedule <> field "toffolis" baseline then fail ("QEC step " ^ key ^ " changed toffolis");
    if field "units" schedule <> units then fail ("QEC step " ^ key ^ " changed its units");
    require_quantity ("QEC step increment " ^ key) (rational (field "exact_ns" (field "increment" step)))
      (Q.sub (runtime schedule) before);
    runtime schedule) (runtime on_program) qec_steps in
  runtime baseline

let scalar_record ~paper ~key ~layer ~artifact ~assumptions ~obligations stage =
  validate_scalar stage;
  let prices,price_source = match field "primitive_prices_ns" stage with
    | `Assoc (_::_) as p -> p,"stage.primitive_prices_ns"
    | `Null -> (match field key (field "stage_prices" paper) with
        | `Assoc (_::_) as p -> p,"paper.stage_prices."^key
        | `Null -> (match field "prices" paper with
            | `Assoc (_::_) as p -> p,"paper.prices"
            | _ -> fail "missing scalar price contract")
        | _ -> fail "invalid stage price contract")
    | _ -> fail "invalid scalar price contract" in
  let contract = match field "profile_name" stage with
    | `String _ as p -> p
    | `Null -> text (str "contract_id" paper)
    | _ -> fail "invalid scalar contract name" in
  `Assoc ["layer",text layer;"evidence_type",text "conditional_cost_evaluation";
    "runtime",runtime_json stage;"source_status",field "status" stage;
    "input_artifact",text artifact;"producer",producer stage;
    "contract_name",contract;"price_contract",prices;"price_contract_source",text price_source;
    "checked_dependency_schedule",`Bool false;"retained_assumptions",strings assumptions;
    "outstanding_obligations",strings obligations]

let transition from_stage to_stage kind reason = `Assoc [
  "from",text from_stage;"to",text to_stage;"comparison_kind",text kind;
  "checked_gap_eligible",`Bool false;"reason",text reason]

let common_timing_obligations = [
  "Independently check the full source/PPM/QEC dependency schedule, including classical outcomes and readiness, under the retained service contract.";
  "Establish the selected compilation and service refinement premises at the complete input point; semantic theorems alone do not establish these times.";
  "Discharge code/protocol fault-tolerance and stochastic premises separately; no end-to-end physical success is certified by this cost evaluation."]

let paper_paths = function
  | "ge2021" -> "FormalRV/Audit/GidneyEkera2021/", "GE2021", "Resource/Inputs/RuntimeGap/execution.inputs",
      "GE2021.qec", "Resource/Reports/PaperPoint/vm.json", "Resource/Inputs/RuntimeGap/paper_title.machine"
  | "gidney2025" -> "FormalRV/Audit/Gidney2025/", "Gidney2025", "Resource/Inputs/Instance/rsa2048.inputs",
      "Resource/Inputs/Counterfactual_q1054k_guard_windows/Gidney2025.qec",
      "Resource/Inputs/Counterfactual_q1054k_guard_windows/vm_local_q1054k_c814a79d_memory_tails.json",
      "Resource/Inputs/Counterfactual_q1054k_guard_windows/local_q1054k.machine"
  | "cainxu" -> "FormalRV/Audit/CainXu2026/", "CainXu2026", "Resource/System/Full/CainXu2026.paper_point.inputs",
      "CainXu2026.qec", "", ""
  | _ -> fail "unknown paper"

let system_record ~root ~name ~pairs paper =
  let prefix,stem,input,_,receipt,machine = paper_paths name in
  let stage = field "system" (field "stages" paper) in
  if name = "cainxu" then begin
    expect "status" (text "PINNED_RESOURCE_VALIDATED_SCHEDULE") stage;
    expect "source" (text (prefix ^ "Resource/System/README.md#the-verdict-under-the-raised-limits-2026-10-13")) stage;
    expect "listing_md5" (text "d6405bac9492a6eca4f8d088fbaf2928") stage;
    require_quantity "CX pinned runtime" (runtime stage) (Q.of_string "99992048350300762000");
    let path = prefix ^ "Resource/System/README.md" in
    let bytes = Artifact_io.read_file (Filename.concat root path) in
    List.iter (fun term -> if not (Prog.contains_sub term bytes) then fail "CX historical resource reference changed")
      ["99992048350300762000";"resource-only-upper-bound";"7c6f8b0ad6b35afc553664e28be2eb41";"not a `--require-specs` verdict"];
    `Assoc ["layer",text "System";"evidence_type",text "pinned_historical_resource_reference";
      "runtime",runtime_json stage;"source",field "source" stage;"listing_md5",field "listing_md5" stage;
      "current_reference_md5",text (digest bytes);"fresh_saved_vm_receipt",`Bool false;
      "historical_qec_md5",text "7c6f8b0ad6b35afc553664e28be2eb41";
      "current_qec_md5",text (require_artifact pairs (prefix^"CainXu2026.qec"));
      "retained_assumptions",strings ["Historical serial LP24 schedule, actual-services resource-only mode; one factory active despite 1160 installed; no --require-specs verdict."];
      "outstanding_obligations",strings ["Retain a matching full VM receipt and historical listing; rerun current complete selected construction before claiming current System admission.";
        "Complete the documented C6/L2/C5 compiler obligations and protocol/record-causality checks; no physical success claim."]]
  end else begin
    expect "source" (text (prefix ^ receipt)) stage;
    let vm = Yojson.Safe.from_string (Artifact_io.read_file (Filename.concat root (prefix^receipt))) in
    let listing = prefix ^ stem ^ ".sysprog" in
    let listing_md5 = digest (Artifact_io.read_file (Filename.concat root listing)) in
    let machine_md5 = digest (Artifact_io.read_file (Filename.concat root (prefix^machine))) in
    validate_resource_receipt ~stage ~listing_md5
      ~inputs_md5:(require_artifact pairs (prefix^input)) ~machine_md5 vm;
    `Assoc ["layer",text "System";"evidence_type",text "retained_resource_admission_receipt";
      "runtime",runtime_json stage;"source",field "source" stage;"listing",text listing;
      "resource_scope",field "scope" vm;"vm_provenance",field "provenance" vm;
      "require_specs",field "require_specs" (field "provenance" vm);
      "fresh_vm_execution",`Bool false;
      "retained_assumptions",strings ["Authored factory and hardware service contracts; conservative loop/call envelopes and all-taken guards.";
        "Resource admission of the printed finite-machine schedule, not semantic or fault-tolerance verification."];
      "outstanding_obligations",strings ["Classical record causality/SSA, complete declarative protocol interfaces and quantum correctness remain outside this VM receipt.";
        "Relate this separately scheduled construction to the intermediate cost contracts before assigning a checked cross-layer runtime gap.";
        "Discharge physical-error, factory-realization and repetition assumptions separately."]]
  end

let build ?timed ?ppm_refinement ?surface_ppm ?qec_chain ~root ~hierarchy ~logical () =
  (match timed with
  | Some t -> expect "schema" (text "checked-timed-logical-schedule-v1") t;
      ignore (md5 "producing_executable_md5" t)
  | None -> ());
  (match surface_ppm with
  | Some t -> expect "schema" (text "checked-surface-ppm-refinement-v1") t;
      ignore (md5 "producing_executable_md5" t);
      if timed=None then fail "surface PPM refinement requires the timed logical receipt"
  | None -> ());
  (match qec_chain with
  | Some t -> expect "schema" (text "checked-qec-program-continuation-v1") t;
      ignore (md5 "producing_executable_md5" t);
      if timed=None then fail "QEC continuation requires the timed logical receipt"
  | None -> ());
  expect "schema" (text "hierarchical-contract-experiments-v1") hierarchy;
  let papers = List.map (fun name ->
    let paper = field name hierarchy in
    let prefix,stem,input,qec,_,_ = paper_paths name in
    let prog=prefix^stem^".prog" and ppm=prefix^stem^".qppm" and qec=prefix^qec in
    let pairs = validate_artifacts ~root paper in
    List.iter (fun p -> ignore(require_artifact pairs p)) [prefix^input;prog;ppm;qec];
    if name<>"cainxu" then ignore(validate_expanded ~root ~path:prog paper);
    let stages = field "stages" paper in
    let scalar key layer artifact assumptions = key,
      scalar_record ~paper ~key ~layer ~artifact ~assumptions ~obligations:common_timing_obligations (field key stages) in
    let program = scalar "program" "Logical" prog [
      "Full actual source traversal with selected paper-level operation contracts; scalar composition is not an independently checked whole-program dependency schedule.";
      (if name="cainxu" then "Historical source-DAG macro pricing resets factory inventory per macro and differs from the separately checked global-inventory logical schedule."
       else if name="ge2021" then "10 us carry reaction, 13.5 us lookup surgery and fourteen factories per runway piece (135 us per factory); declared parallel runway pieces remain timing assumptions, not a checked schedule."
       else "2 ms per addition/lookup and 1 ms per phaseup; six factories at 150 us per state underpin the paper's aggregate supply allowance, not a per-Toffoli duration. Resource-count theorems are not full schedule certificates.")] in
    let records, transitions = if name="cainxu" then
      [program;
       scalar "ppm_logical_contract" "PPM" ppm ["40 ms per Toffoli equivalent; CCZ and fully certified seven-T UMA forms counted separately; other PPM durations zero.";"The retained 29.599822-day factory reservation is fixed across both PPM price rows; it is not the checked global inventory schedule.";"Only admitted disjoint leaf loops receive the 1160 cap; other composition is serial; unknown guards are envelopes."];
       scalar "ppm" "PPM" ppm ["Same PPM construction/support policy/fixed factory reservation; explicit measurement prices, ideal remaining lower services."];
       scalar "qec_logical_projection" "QEC logical projection" qec ["Selected QEC structure and printed parallelism retained; joint/readout prices 40/3 ms; the same fixed 29.599822-day factory reservation remains, with ideal feedback and other unpriced services."];
       scalar "qec_distance_projection" "QEC distance projection" qec ["Same QEC structure; joint price 16 ms, readout 40/3 ms; all other projected prices retained."];
       scalar "qec" "QEC" qec ["Selected QEC structure with explicit extraction-round durations; ideal unpriced services, no finite decoder/preparation queue check."]],
      [transition "checked_logical" "ppm_logical_contract" "unmatched_construction" "Different service scheduling and factory-inventory contracts; only the logical endpoint has a checked dependency/service schedule.";
       transition "ppm_logical_contract" "ppm" "same_artifact_price_comparison" "Conditional scalar price comparison only; neither PPM row has a full checked dependency schedule.";
       transition "ppm" "qec_logical_projection" "unmatched_construction" "Compilation, parallel composition and readiness policies change; the fixed factory reservation remains the same.";
       transition "qec_logical_projection" "qec_distance_projection" "same_artifact_price_comparison" "Scalar price intervention on the same QEC artifact, not a checked protocol refinement.";
       transition "qec_distance_projection" "qec" "same_artifact_price_comparison" "Scalar printed-round intervention on the same QEC artifact, not a checked protocol refinement."]
    else
      [program;
       scalar "ppm_independent" "PPM" ppm ["The input PPM artifact undergoes the recorded production selection passes; this post-selection pre-code IR is priced, not the raw input text. One logical-outcome readiness charge; serial loops except named runway parallel completion.";"Ideal magic-state availability replaces paper macro factory cadence; code, queues, routing and finite hardware are assumed."];
       scalar "ppm_instant_feedback" "QEC logical projection" qec ["Selected QEC artifact and explicit protocol structure; feedback price zero, all other projected prices fixed."];
       scalar "ppm" "QEC logical projection" qec ["Selected QEC artifact with logical joint-measurement allowance and 10 us per explicit Decode; selected QEC-only transformations are retained.";"Magic, routing and finite decoder/preparation queues remain ideal."];
       scalar "qec" "QEC" qec ["Same selected QEC artifact and explicit Decode prices; printed extraction rounds replace logical joint-measurement allowances.";"Code family and extraction/readout/preparation rules retained; no finite service queues or independent protocol dependency certificate."]],
      [transition "program" "ppm_independent" "unmatched_construction" "Macro composition becomes PPM protocols and embedded factory cadence becomes ideal availability; not an isolated omitted cost.";
       transition "ppm_independent" "ppm" "unmatched_construction" "Selected code protocol, readiness multiplicity and QEC-only transformations change together.";
       transition "ppm_instant_feedback" "ppm" "same_artifact_price_comparison" "Explicit feedback-price intervention on one QEC artifact; both are scalar cost evaluations.";
       transition "ppm" "qec" "same_artifact_price_comparison" "Explicit duration-price intervention on one QEC artifact; both are scalar cost evaluations."] in
    let checked_records, extra = if name="cainxu" then begin
      let comparison = validate_checked_identity ~root ~source_path:prog ~input_path:(prefix^input)
        ~hierarchy_paper:paper logical in
      let checked = field "cainxu" logical in
      let refinement = match ppm_refinement with
        | None -> []
        | Some p ->
            let before,after = validate_ppm_refinement ~root ~source_path:prog
              ~input_path:(prefix^input) ~logical p in
            let refined = field "cainxu" p in
            ["checked_ppm_toffoli_templates",`Assoc ["layer",text "PPM (Toffoli service)";
              "evidence_type",text "checked_conditional_ppm_service_refinement";
              "runtime",runtime_json (field "ppm_refined_schedule" refined);
              "scope",field "scope" refined;"producer",producer p;
              "installed_artifact_identity",field "installed_artifact_identity" refined;
              "templates",field "templates" refined;
              "verified_checks",field "verified_checks" refined;
              "retained_assumptions",field "retained_assumptions" refined;
              "outstanding_obligations",strings [
                "Clifford rotations, measurements and classical work outside the Toffoli templates still have zero duration; timing them requires an event-level PPM schedule of the whole macro.";
                "Corrections are immediate and all-taken; a deferred or parallel correction scheme would need its own checked template.";
                "QEC realization of the 40/3-ms measurement, factory hardware, layout and physical success remain premises."];
              "matched_increment",`Assoc ["from",text "checked_logical";
                "increment",Gap_attribution.quantity (Q.sub after before);
                "denominator",Gap_attribution.quantity before;
                "percent_of_logical_runtime",`Float (Gap_attribution.percent ~denominator:before (Q.sub after before))];
              "installed_qec_toffoli_requests",field "installed_qec_toffoli_requests" refined;
              "qppm_seven_t_sensitivity",field "qppm_seven_t_sensitivity" refined;
              "logical_qubits",field "logical_qubits" refined]] in
      ["checked_logical",`Assoc ["layer",text "Logical";"evidence_type",text "checked_conditional_source_service_schedule";
        "runtime",runtime_json (field "schedule" checked);"scope",field "scope" checked;
        "producer",producer logical;"expanded_program_md5",field "expanded_program_md5" logical;
        "hierarchy_expanded_identity",text comparison;"verified_checks",field "verified_checks" checked;
        "retained_assumptions",field "retained_assumptions" checked;
        "outstanding_obligations",strings ["Logical correctness, source inputs, zero-cost operations and the stated Toffoli/factory service contract remain premises.";
          (if ppm_refinement=None then "No matching checked PPM/QEC refinement, physical code/factory/routing implementation, stochastic success or optimality certificate."
           else "The PPM refinement covers only the Toffoli service; no checked QEC or System refinement, physical implementation, stochastic success or optimality certificate.")]]]
      @ refinement, []
    end else match Option.map (field name) timed with
      | None | Some `Null -> [], ["logical_schedule_certificate",text "NOT_AVAILABLE"]
      | Some t ->
          ignore (validate_timed ~root ~source_path:prog ~input_path:(prefix^input)
            ~hierarchy_paper:paper t);
          let program_runtime = runtime (field "program" stages) in
          let checked_runtime = runtime (field "schedule" t) in
          ["checked_logical",`Assoc ([
            "layer",text "Logical";"evidence_type",text "checked_conditional_timed_logical_schedule";
            "runtime",runtime_json (field "schedule" t);"scope",field "scope" t;
            "producer",producer (Option.get timed);
            "expanded_program_md5",field "expanded_program_md5" t;
            "hierarchy_expanded_identity",text "MATCHED";
            "services",field "services" t;"factory",field "factory" t;
            "runtime_by_macro",field "runtime_by_macro" (field "schedule" t);
            "verified_checks",field "verified_checks" t;
            "retained_assumptions",field "retained_assumptions" t;
            "branch_policy",field "branch_policy" t] @
            (match field "author_budget_tests" t with `Null -> [] | b -> ["author_budget_tests",b]) @
            ["relation_to_program_contract",`Assoc[
               "program_contract_runtime",Gap_attribution.quantity program_runtime;
               "checked_runtime",Gap_attribution.quantity checked_runtime;
               "difference",Gap_attribution.quantity (Q.sub checked_runtime program_runtime);
               "scope",text "Same source, input and paper service constants. The Program row composes author operation budgets; the checked row schedules every actual source event. The difference is a same-layer contract/schedule comparison, not a cross-layer gap."];
             "outstanding_obligations",strings ["Logical correctness, source inputs, zero-duration Clifford/measurement/classical work and the stated Toffoli/factory service contract remain premises.";
               "No matching checked PPM/QEC refinement, physical code/factory/routing implementation, stochastic success or optimality certificate."]])] @
          (match Option.map (field name) surface_ppm with
          | None | Some `Null -> []
          | Some sp ->
              let capped,before,after = validate_surface_ppm ~root ~source_path:prog
                ~input_path:(prefix^input) ~timed_paper:t sp in
              let refined = field "ppm_toffoli_templates" sp and comparison = field "comparison" sp in
              (if Q.equal capped before then [] else
                ["checked_logical_uncapped",`Assoc [
                  "layer",text "Logical";"evidence_type",text "checked_conditional_timed_logical_schedule";
                  "runtime",runtime_json (field "schedule" (field "logical_without_caps" sp));
                  "scope",text "The same checked logical schedule without the Toffoli-level concurrency caps, which have no template-level meaning; the matched baseline of the PPM template refinement.";
                  "cap_sensitivity",Gap_attribution.quantity (Q.sub capped before)]]) @
              ["checked_ppm_toffoli_templates",`Assoc ([
                "layer",text "PPM (Toffoli service)";
                "evidence_type",text "checked_conditional_ppm_template_schedule";
                "runtime",runtime_json (field "schedule" refined);"scope",field "scope" refined;
                "producer",producer (Option.get surface_ppm);
                "installed_artifact_identity",field "installed_artifact_identity" sp;
                "templates",field "templates" sp;
                "runtime_by_macro",field "runtime_by_macro" (field "schedule" refined);
                "verified_checks",field "verified_checks" refined;
                "retained_assumptions",field "retained_assumptions" refined;
                "outstanding_obligations",strings [
                  "Clifford rotations, measurements and classical work outside the Toffoli templates still have zero duration.";
                  "QEC realization of the joint-measurement and reaction durations, factory hardware, layout and physical success remain premises."];
                "matched_increment",`Assoc [
                  "from",text (if Q.equal capped before then "checked_logical" else "checked_logical_uncapped");
                  "increment",Gap_attribution.quantity (Q.sub after before);
                  "denominator",Gap_attribution.quantity before;
                  "percent_of_logical_runtime",`Float (Gap_attribution.percent ~denominator:before (Q.sub after before));
                  "staged",field "staged" comparison]] @
                (match field "author_budget_tests" refined with `Null -> [] | b -> ["author_budget_tests",b]))]) @
          (match Option.map (field name) qec_chain with
          | None | Some `Null -> []
          | Some qc ->
              let baseline = validate_qec_chain ~root ~source_path:prog ~input_path:(prefix^input) ~timed_paper:t qc in
              let capped = runtime (field "schedule" t) in
              (match Option.map (field name) surface_ppm with
              | Some sp when sp <> `Null -> require_quantity "QEC chain/surface PPM baseline"
                  (runtime (field "schedule" (field "logical_without_caps" sp))) baseline
              | _ -> ());
              (* The uncapped baseline appears once, from whichever receipt carries it. *)
              (if Q.equal capped baseline || surface_ppm <> None then [] else
                ["checked_logical_uncapped",`Assoc [
                  "layer",text "Logical";"evidence_type",text "checked_conditional_timed_logical_schedule";
                  "runtime",runtime_json (field "schedule" (field "logical_without_caps" qc));
                  "scope",text "The same checked logical schedule without the Toffoli-level concurrency caps; the matched baseline of the QEC continuation.";
                  "cap_sensitivity",Gap_attribution.quantity (Q.sub capped baseline)]]) @
              (let d = field "logical_on_qec_program" qc in
               ["checked_logical_on_qec_program",`Assoc [
                  "layer",text "Logical (on the QEC program's composition)";
                  "evidence_type",text "checked_conditional_qec_event_schedule";
                  "runtime",runtime_json (field "schedule" d);
                  "description",field "description" d;
                  "producer",producer (Option.get qec_chain);"qec_md5",field "qec_md5" qc;
                  "services",field "services" d;
                  "runtime_by_unit",field "runtime_by_unit" (field "schedule" d);
                  "logical_qubits",field "logical_qubits" (field "schedule" d);
                  "author_budget_tests",field "author_budget_tests" d;
                  "composition_difference",Gap_attribution.quantity
                    (Q.sub (runtime (field "schedule" d)) baseline)]]) @
              List.map (fun key ->
                let step = field key (field "steps" qc) in
                "checked_"^key,`Assoc [
                  "layer",text (if key="ppm_toffoli_requests" then "PPM (Toffoli requests of the QEC program)" else "QEC");
                  "evidence_type",text "checked_conditional_qec_event_schedule";
                  "runtime",runtime_json (field "schedule" step);
                  "change",field "change" step;"description",field "description" step;
                  "producer",producer (Option.get qec_chain);"qec_md5",field "qec_md5" qc;
                  "system_listing_compiles_this_qec",field "system_listing_compiles_this_qec" qc;
                  "services",field "services" step;
                  "runtime_by_unit",field "runtime_by_unit" (field "schedule" step);
                  "dependency_only_runtime",field "dependency_only_runtime" (field "schedule" step);
                  "logical_qubits",field "logical_qubits" (field "schedule" step);
                  "latest_start_schedules_accepted",field "latest_start_schedules_accepted" step;
                  "author_budget_tests",field "author_budget_tests" step;
                  "increment",field "increment" step;
                  "composition",text "Every call of a unit gadget and every run of loose statements of the installed QEC program is one checked unit; no operation of the program is untimed.";
                  "outstanding_obligations",strings [
                    "Capacities (routing, decoders, gates in flight, physical qubits) are unlimited; only the stated factory model and dependencies bind.";
                    "Guards are reserved as taken and macros keep barriers; the schedule is checked, not optimal.";
                    "Physical layout, routing and success remain System and physical premises."]]) qec_steps),
          ["logical_schedule_certificate",text "checked_logical"] in
    let transitions = if name="cainxu" then
        (match List.assoc_opt "checked_ppm_toffoli_templates" checked_records with
        | None -> transitions
        | Some stage -> transitions @ [`Assoc [
            "from",text "checked_logical";"to",text "checked_ppm_toffoli_templates";
            "comparison_kind",text "matched_checked_service_refinement";
            "checked_gap_eligible",`Bool true;
            "matched_increment",field "matched_increment" stage;
            "reason",text "Both endpoints are checked schedules of the same complete workload, input, service trace, factory contract, barriers and immediate corrections; the installed PPM artifact is the production compilation of the source and every Toffoli template instance is checked against it. Only the 40-ms Toffoli group service is replaced by the checked template makespan."]])
      else if not (List.mem_assoc "logical_schedule_certificate" extra)
      || List.assoc "logical_schedule_certificate" extra <> text "checked_logical" then transitions
      else transitions @
        (match List.assoc_opt "checked_ppm_toffoli_templates" checked_records with
        | None -> []
        | Some stage ->
            let from=field "from" (field "matched_increment" stage) |> to_string in
            (if from="checked_logical_uncapped" then [transition "checked_logical" "checked_logical_uncapped"
              "same_layer_service_sensitivity" "Only the Toffoli-level concurrency caps are dropped; same source events and services."] else []) @
            [`Assoc ["from",text from;"to",text "checked_ppm_toffoli_templates";
              "comparison_kind",text "matched_checked_service_refinement";
              "checked_gap_eligible",`Bool true;
              "matched_increment",field "matched_increment" stage;
              "reason",text "Both endpoints are checked schedules of the same complete workload, input, macros, barriers, factories, guards and budgets; the installed PPM program is the production compilation of the source and every Toffoli template instance is checked against it. Only each Toffoli's logical service is replaced by its installed template's events."]]) @ [
        transition "program" "checked_logical" "same_layer_contract_versus_schedule"
          "Author operation budgets versus a checked schedule of the same source events under the same services; not a cross-layer gap.";
        transition "checked_logical" "ppm_independent" "unmatched_construction"
          "The PPM row is a scalar cost evaluation of a different representation with ideal magic supply; only the logical endpoint has a checked schedule."] @
        (if not (List.mem_assoc "checked_ppm_toffoli_requests" checked_records) then [] else
          let base = if List.mem_assoc "checked_logical_uncapped" checked_records then "checked_logical_uncapped" else "checked_logical" in
          let uncapped_transition = if base = "checked_logical_uncapped" && surface_ppm = None then
            [transition "checked_logical" "checked_logical_uncapped" "same_layer_service_sensitivity"
              "Only the Toffoli-level concurrency caps are dropped; same source events and services."] else [] in
          let diagnostic = field "logical_on_qec_program" (field name (Option.get qec_chain)) in
          let reasons = [
            "ppm_toffoli_requests","Only each Toffoli's logical service is replaced by the events of the request the installed QEC program makes for it (state, merges, readouts, decodes and the corrections they guard), at the PPM joint, readout and reaction times; everything else stays free.";
            "qec_protocol","Only the remaining QEC operations (Clifford merges, fan-outs, Hadamards, readouts and decodes outside the Toffoli requests) become timed at the same abstract times.";
            "qec_machine_rounds","Only the primitive durations change: d rounds of the machine's validated round gadget per merge, one round per readout, and its decoder latency.";
            "qec_machine_magic_on_demand","Only the factory model changes: each state is produced on request with the machine's latency on one of its factories, instead of drawn from stocked factories."] in
          let stage k = List.assoc ("checked_"^k) checked_records in
          let _,chain = List.fold_left (fun (from,acc) key ->
            let before = runtime (List.assoc from checked_records) and after = runtime (stage key) in
            "checked_"^key,acc @ [`Assoc [
              "from",text from;"to",text ("checked_"^key);
              "comparison_kind",text "matched_checked_service_refinement";
              "checked_gap_eligible",`Bool true;
              "matched_increment",`Assoc ["from",text from;
                "increment",Gap_attribution.quantity (Q.sub after before);
                "denominator",Gap_attribution.quantity before;
                "percent_of_previous_runtime",`Float (Gap_attribution.percent ~denominator:before (Q.sub after before))];
              "reason",text ("Both endpoints are checked event schedules of the same complete workload, input, checked units, factories and guard policy on the same installed QEC program. "^List.assoc key reasons)]])
            ("checked_logical_on_qec_program",[]) qec_steps in
          let same = field "system_listing_compiles_this_qec" (stage "qec_machine_magic_on_demand") = `Bool true in
          uncapped_transition @ chain @
          [`Assoc ["from",text base;"to",text "checked_logical_on_qec_program";
            "comparison_kind",text "same_service_composition_check";"checked_gap_eligible",`Bool false;
            "logical_runtime",runtime_json (List.assoc base checked_records);
            "qec_program_runtime",runtime_json (field "schedule" diagnostic);
            "difference",Gap_attribution.quantity
              (Q.sub (runtime (field "schedule" diagnostic)) (runtime (List.assoc base checked_records)));
            "reason",text "The authors' Toffoli services on the source's composition and on the QEC program's own composition (its units, Clifford work free); the matched chain below starts from the latter, so the composition difference, if any, is not counted as a service gap."]] @
          [transition "checked_qec_machine_magic_on_demand" "system"
            (if same then "same_qec_artifact_system_schedule" else "unmatched_construction")
            (if same then "The System listing is compiled from this same QEC program and validated by the independent VM on the finite machine; its schedule, routing, layout and service reservations are the System compiler's, so the difference measures that schedule and the finite services together, not one isolated assumption."
             else "The System listing is compiled from a different QEC program (cold storage and specialization); its difference is a construction comparison.")]) in
    let semantic_refs = if name="ge2021" then [prefix^"Semantic/Compilation/ArtifactMeetsSpec.lean";prefix^"Resource/Logical/Runway/TopColumn.lean"]
      else if name="gidney2025" then [prefix^"Semantic/Compilation/EndToEnd.lean";prefix^"Semantic/Compilation/ArtifactIsTheCompilation.lean";prefix^"Resource/Logical/Gadgets/Program.lean"]
      else ["compiler/analysis/system_sensitivity/logical_schedule.ml";"compiler/analysis/system_sensitivity/cx_layer_profile.ml"] in
    let contract_metadata=`Assoc (List.filter_map (fun key -> match field key paper with
      | `Null -> None | value -> Some(key,value))
      ["inputs_overrides";"parallel_contracts";"independent_ppm_options";
       "unavailable_large_scalars_or_bounded_tables";"contract_id";"paper_sources"]) in
    name,`Assoc (["artifacts",field "artifacts" paper;
      "retained_contract_metadata",contract_metadata;
      "semantic_and_resource_sources",strings semantic_refs;
      "semantic_scope_note",text (if name="gidney2025" then "Conditional 52-gadget source-to-PPM semantics is separate from timing. The resource theorem's six-prime witness is not the complete 21,696-prime point. Selected QEC mixes Surface and YokedSurface; the 10.60-day stochastic premise is not the current 6.65-day VM receipt."
        else "Conditional compilation/count facts do not themselves establish a dependency schedule, code protocol or physical success at this runtime.");
      "stages",`Assoc(records @ checked_records @ ["system",system_record ~root ~name ~pairs paper]);
      "transitions",`List(transitions @ [transition "qec" "system" "unmatched_construction"
        "Finite-machine schedule, guard policy and possibly selected historical construction differ; System resource admission does not certify a matched lower-layer gap."])] @ extra))
    ["ge2021";"gidney2025";"cainxu"] in
  let matched = List.concat_map (fun (name,paper) ->
    match field "transitions" paper with
    | `List ts -> List.filter_map (fun t ->
        if field "checked_gap_eligible" t = `Bool true then
          Some (`Assoc (["paper",text name] @ to_assoc t)) else None) ts
    | _ -> []) papers in
  `Assoc (["schema",text "verification-scope-v1";
    "scope",text "Classification and identity validation of retained evidence; no schedules are rerun and no new circuit, timing, protocol or physical proof is produced.";
    "matched_checked_lower_layer_gaps",`List matched] @ papers)
