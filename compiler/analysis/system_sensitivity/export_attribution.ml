open Gap_attribution

let member k j = Yojson.Safe.Util.member k j
let text = Yojson.Safe.Util.to_string

let numeric = function
  | `Int n -> of_int n
  | `Intlit s | `String s -> decimal s
  | `Float f -> Q.of_float f
  | _ -> invalid_arg "expected numeric observation"

let checked_equal name actual expected =
  if not (Q.equal actual expected) then failwith (name ^ ": source observation changed")

let ge2021 root =
  let prefix = "FormalRV/Audit/GidneyEkera2021/Resource/Reports/" in
  let vm_rel = prefix ^ "PaperPoint/vm.json" in
  let model_rel = prefix ^ "GapStudy_2026_10_08/papermodel/paper_model_sweep.json" in
  let vm = Yojson.Safe.from_file (Filename.concat root vm_rel) in
  if text (member "listing_md5" vm) <> "0e37795ba1beb9beffcad9ea00107ad5" then
    failwith "GE2021: attribution requires the pinned current listing";
  let listing =
    Formalrv_compile.Artifact_io.read_file
      (Filename.concat root "FormalRV/Audit/GidneyEkera2021/GE2021.sysprog")
  in
  if Digest.to_hex (Digest.string listing) <> text (member "listing_md5" vm) then
    failwith "GE2021: current joined listing does not match the pinned report";
  if text (member "status" vm) <> "RESOURCE_VALIDATED" then failwith "GE2021 verdict changed";
  let full = numeric (member "runtime_upper_bound_ns" vm) in
  let contract name = numeric (member "runtime_ns" (member name (member "contracts" vm))) in
  let lookup = contract "unaryQROMSegCoh"
  and adder = contract "gRunwayAdd"
  and unlookup = contract "ge2021Unlookup"
  and loaded = contract "gLaRwAtLoaded" in
  let raw = contract "gLaRunwayAt" in
  checked_equal "lookup addition composition" raw (sum [ lookup; adder; unlookup ]);
  let model = Yojson.Safe.from_file (Filename.concat root model_rel) in
  let run =
    List.find (fun x -> member "label" x = `String "default") (Yojson.Safe.Util.to_list (member "runs" model))
  in
  let grid = member "optimizer_paper_grid" run in
  checked_equal "paper trip count" (numeric (member "inner_loop_count" grid)) (of_int 505965);
  (* Decimal literals retain the printed estimator precision; the pinned JSON
     cross-check catches an accidental switch of estimator point. *)
  let paper_lookup = decimal "13810500"
  and paper_add = decimal "21230000"
  and paper_unlookup = decimal "863578.0219528517" in
  List.iter
    (fun (field, ns) ->
      let seen = Q.to_float (numeric (member field grid)) *. 1e6 in
      if abs_float (seen -. Q.to_float ns) > 0.001 then failwith (field ^ " source changed"))
    [ ("t_lookup_ms", paper_lookup); ("t_add_ms", paper_add); ("t_unlookup_ms", paper_unlookup) ];
  let paper_la = sum [ paper_lookup; paper_add; paper_unlookup ] in
  let baseline = scale 505965 paper_la in
  let count = 2 * 606 * 418 in
  let modexp = contract "gModExpIdealLoaded" and iqft = contract "gIdealIQFT" in
  let preparation = scale 2 (contract "gePrepareRunways") in
  let copy = scale count (sub loaded raw) in
  let fold = sub modexp (scale count loaded) in
  checked_equal "fold/unfold composition" fold
    (scale (2 * 606) (add (contract "geFoldRunways") (contract "geUnfoldRunways")));
  let tail = sub full (sum [ modexp; iqft; preparation ]) in
  let look_gap = scale count (sub lookup paper_lookup) in
  let items =
    [
      item "trip-count" "Exact window count" (scale (count - 505965) paper_la);
      item "lookup" "Encoded lookup instead of the paper lookup budget" look_gap;
      item "addition" "Encoded runway addition instead of the paper adder budget"
        (scale count (sub adder paper_add));
      item "unlookup" "Measured unlookup instead of the paper unlookup budget"
        (scale count (sub unlookup paper_unlookup));
      item "copies" "Loaded-register copies" copy;
      item "fold-unfold" "Runway fold and unfold" fold;
      item "preparation" "Two coset preparations" preparation;
      item "iqft" "Chosen coherent inverse QFT" iqft;
      item "top-residual" "Remaining top-level readout and scheduling" tail;
    ]
  in
  let gap = sub full baseline in
  let per_node name label ns note = item ~note name label (scale (count * 1023) (integer ns)) in
  let per_leaf name label ns note = item ~note name label (scale (count * 1024) (integer ns)) in
  let node_note =
    "Disjoint printed issue-boundary interval in the selected schedule; overlapping primitive work is not \
     added again. Not a reoptimized marginal saving."
  in
  let node =
    [
      per_node "magic-interval" "CCZ service-latency charge" "135000" node_note;
      per_node "injection-prefix" "Remaining injection/measurement prefix" "148020" node_note;
      per_node "between-children" "CNOT toggle between recursive children" "188075" node_note;
      per_node "node-uncompute" "Post-child CNOT, measurement and reset segment" "283165" node_note;
      per_node "node-correction" "Conditional phase-correction segment" "188075" node_note;
    ]
  in
  let leaves =
    [
      per_leaf "leaf-frames" "Serial output-frame updates (80 ns x 2048)" "163840"
        "Chosen compiler's frame-update policy.";
      per_leaf "leaf-decode" "Decoder input-volume term" "75994"
        "Printed integer clock term at the fixed output width.";
      per_leaf "leaf-cat" "Cat-state layer term" "48600" "Printed 27 x 150 ns x 12 term.";
      per_leaf "leaf-preparation" "Leaf preparation and control merge" "136625" node_note;
      per_leaf "leaf-fanout" "Fanout merge fixed rounds and support" "117700" node_note;
      per_leaf "leaf-extraction" "Member extraction rounds" "60750" node_note;
      per_leaf "leaf-reaction" "Decoder and reaction intervals" "55350" node_note;
      per_leaf "leaf-parity" "Classical parity processing" "1080" node_note;
      per_leaf "leaf-readout" "Terminal leaf readout and decode" "10550" node_note;
    ]
  in
  checked_equal "lookup node and leaf decomposition" lookup
    (add (scale 1023 (integer "942335")) (scale 1024 (integer "670489")));
  reconcile ~expected:(scale (count * 1023) (integer "942335")) node;
  reconcile ~expected:(scale (count * 1024) (integer "670489")) leaves;
  let lookup_parts =
    node @ leaves
    @ [
        item
          ~note:"Subtract the author's existing lookup charge once; it is not an omitted cost."
          "paper-lookup-credit" "Credit for the paper's lookup budget"
          (Q.neg (scale count paper_lookup));
      ]
  in
  let stair =
    staircase_json ~id:"ge2021-current" ~title:"GE2021: same-listing contract-cost substitution"
      ~kind:"fixed-schedule additive accounting; not a rescheduled counterfactual" ~baseline ~full
      ~notes:
        [
          "Frozen current listing and source multiplicities; the paper-model component prices are replaced \
           one at a time. Other selected operation durations are held fixed.";
          "Each row is a contribution to the selected schedule's excess over the matched estimator replay. \
           It is not a lower bound on necessary overhead or a newly VM-admitted execution with work deleted.";
          "PPM, QEC and System costs are interleaved inside gadgets. The nested lookup partition identifies \
           printed clock segments rather than inventing separate layer-only runtimes.";
          "The selected coherent IQFT differs from the paper's optimized readout; its charge is a \
           construction choice, not a necessary readout cost.";
        ]
      ~sources:
        [
          vm_rel;
          model_rel;
          "GE2021.sysprog joined lines 33934-33937, 33972-33977, 34002-34027: three serial lookup-addition \
           components, loaded copies and loop multiplicities";
          "GE2021.sysprog joined lines 17417-19350: recursive-node issue boundaries; 19469-19593: \
           output-leaf clock terms";
        ]
      items
  in
  let adder_parts =
    [
      item "maj" "Repeated MAJ stages (1060 x 103250 ns)" (scale (count * 1060) (integer "103250"));
      item "uma" "Repeated UMA stages (1059 x 257600 ns)" (scale (count * 1059) (integer "257600"));
      item "adder-boundary" "Adder boundary operations" (scale count (integer "1954690"));
      item "paper-adder-credit" "Credit for the paper's adder budget" (Q.neg (scale count paper_add));
    ]
  in
  checked_equal "unlookup parity grid" (contract "maskedPhaseParity") (integer "192670720");
  checked_equal "unlookup output phaseup"
    (sub (contract "ge2021UnlookPhaseup") (contract "maskedPhaseParity"))
    (integer "92195144");
  let unlookup_parts =
    [
      item "parity-grid" "Chosen 32 x 32 parity grid" (scale count (integer "192670720"));
      item "phaseup-reset" "Output phaseup and reset" (scale count (integer "92195144"));
      item "power-products" "Address power products and release"
        (scale count (scale 2 (add (contract "powerProduct") (contract "powerProductRelease"))));
      item "paper-unlookup-credit" "Credit for the paper's unlookup budget"
        (Q.neg (scale count paper_unlookup));
    ]
  in
  `Assoc
    [
      ("staircase", stair);
      ( "lookup_detail",
        partition_json ~id:"ge2021-lookup"
          ~label:"Nested attribution of the encoded-lookup gap; same whole-program denominator"
          ~gap ~expected:look_gap lookup_parts );
      ( "adder_detail",
        partition_json ~id:"ge2021-adder"
          ~label:"Two simultaneous runway pieces: critical-piece MAJ and UMA pitches, including overlap"
          ~gap
          ~expected:(scale count (sub adder paper_add))
          adder_parts );
      ( "unlookup_detail",
        partition_json ~id:"ge2021-unlookup"
          ~label:"Selected unlookup construction: parity grid, output phaseup and address work"
          ~gap
          ~expected:(scale count (sub unlookup paper_unlookup))
          unlookup_parts );
    ]

let gidney2025 root observation =
  List.iter
    (fun key ->
      let input = member key (member "inputs" observation) in
      let contents =
        Formalrv_compile.Artifact_io.read_file (Filename.concat root (text (member "path" input)))
      in
      if Digest.to_hex (Digest.string contents) <> text (member "joined_md5" input) then
        failwith ("G25 current " ^ key ^ " changed since the experiment"))
    [ "program"; "qec" ];
  let price = member "source_price" observation in
  let family_price = member "prices_ns" price and counts = member "per_prime" price in
  let families = [ "addition"; "lookup"; "phaseup" ] in
  let derivation = Yojson.Safe.Util.to_list (member "per_prime_derivation" price) in
  List.iter
    (fun family ->
      let derived =
        sum
          (List.map
             (fun row ->
               mul (numeric (member "iterations" row)) (numeric (member (family ^ "_per_iteration") row)))
             derivation)
      in
      checked_equal ("G25 per-prime " ^ family) derived (numeric (member family counts)))
    families;
  let qft_calls =
    sum
      (List.map
         (fun width -> sub (numeric width) Q.one)
         (Yojson.Safe.Util.to_list (member "qft_widths" price)))
  in
  checked_equal "G25 QFT additions" qft_calls (numeric (member "qft_additions" price));
  let charge counts =
    sum
      (List.map
         (fun family -> mul (numeric (member family counts)) (numeric (member family family_price)))
         families)
  in
  let baseline =
    sum
      [
        mul (numeric (member "prime_count" price)) (charge counts);
        charge (member "tail_counts" price);
        mul (numeric (member "qft_additions" price)) (numeric (member "addition" family_price));
      ]
  in
  checked_equal "G25 source-price reconstruction" baseline (numeric (member "runtime_ns" price));
  let pinned = member "baseline" observation in
  (* The full point is the installed listing of the seven-audit standard and its strict VM report. *)
  if text (member "listing_md5" pinned) <> "2bc9b0968a731a86e12f78cc36d113c8" then
    failwith "G25 baseline listing changed";
  let full = numeric (member "runtime_ns" pinned) in
  checked_equal "G25 pinned full runtime" full (integer "583201379307414");
  let recorded =
    Yojson.Safe.from_file (Filename.concat root "FormalRV/Audit/Gidney2025/Resource/Inputs/Standard/vm.json")
  in
  if
    member "status" recorded <> `String "RESOURCE_VALIDATED"
    || member "listing_md5" (member "provenance" recorded) <> member "listing_md5" pinned
  then failwith "G25 cited baseline admission disagrees with the installed standard VM report";
  checked_equal "G25 recorded baseline runtime" full (numeric (member "runtime_upper_bound_ns" recorded));
  let runs = Yojson.Safe.Util.to_list (member "runs" observation) in
  let predecessor = ref "baseline" in
  List.iter
    (fun r ->
      if member "predecessor" r <> `String !predecessor then
        failwith "G25 counterfactual order disagrees with its declared predecessor";
      predecessor := text (member "id" r))
    runs;
  let admitted r =
    if text (member "status" r) <> "RESOURCE_VALIDATED" then
      failwith "G25 service attribution requires resource-admitted points";
    let receipt = member "vm_report" r in
    let provenance = member "provenance" receipt in
    if
      member "status" receipt <> member "status" r
      || member "listing_md5" provenance <> member "listing_md5" r
      || member "machine_md5" provenance <> member "machine_md5" r
      || member "inputs_md5" provenance <> member "md5" (member "instance" (member "inputs" observation))
      || member "full_resource_validation" receipt <> `Bool true
    then failwith "G25 observation disagrees with its VM receipt";
    checked_equal "G25 observation/receipt runtime"
      (numeric (member "runtime_ns" r))
      (numeric (member "runtime_upper_bound_ns" receipt));
    (text (member "id" r), text (member "label" r), numeric (member "runtime_ns" r))
  in
  let points = List.map admitted runs in
  let rows = removal_chain ~baseline ~full points in
  let gap = sub full baseline in
  let operation_accounting =
    match member "operation_accounting" observation with
    | `Null -> `Null
    | op ->
        let current =
          Formalrv_compile.Artifact_io.read_file (Filename.concat root (text (member "listing" op)))
        in
        if
          Digest.to_hex (Digest.string current) <> text (member "listing_md5" pinned)
          || member "listing_md5" op <> member "listing_md5" pinned
        then failwith "G25 operation accounting listing changed";
        let receipt = member "vm_report" (member "probe" op) in
        if
          member "status" receipt <> `String "RESOURCE_BOUND"
          || member "listing_md5" (member "provenance" receipt) <> member "listing_md5" pinned
        then failwith "G25 localized accounting receipt changed";
        let contract name = numeric (member "runtime_ns" (member name (member "contracts" receipt))) in
        let prime_count = numeric (member "prime_count" price) in
        checked_equal "G25 accounting prime count" prime_count (numeric (member "prime_count" op));
        let loops = Yojson.Safe.Util.to_list (member "per_prime_loops" op) in
        let span row = numeric (member "ns" row) and price_ns row = numeric (member "price_ns" row) in
        List.iter
          (fun row ->
            checked_equal (text (member "contract" row)) (span row) (contract (text (member "contract" row)));
            checked_equal "G25 loop price" (price_ns row) (charge (member "price_counts" row)))
          loops;
        let one_prime = sum (List.map span loops) and one_price = sum (List.map price_ns loops) in
        checked_equal "G25 one-prime reported bound" one_prime
          (numeric (member "runtime_upper_bound_ns" receipt));
        checked_equal "G25 one-prime source-price" one_price (charge counts);
        let loop_rows =
          List.map
            (fun row ->
              item
                (text (member "id" row))
                (text (member "contract" row))
                (mul prime_count (sub (span row) (price_ns row))))
            loops
        in
        let outside = sub full (mul prime_count one_prime)
        and outside_price = sub baseline (mul prime_count one_price) in
        checked_equal "G25 outside-prime span" outside (numeric (member "outside_prime_ns" op));
        checked_equal "G25 outside-prime price" outside_price (numeric (member "outside_prime_price_ns" op));
        let parts ~multiplier json =
          List.map
            (fun row -> item (text (member "id" row)) (text (member "label" row)) (mul multiplier (span row)))
            (Yojson.Safe.Util.to_list json)
        in
        let find_loop name = List.find (fun row -> member "id" row = `String name) loops in
        let loop1 = member "loop1_detail" op and unloop3 = member "unloop3_detail" op in
        let loop1_n = numeric (member "iterations_per_prime" loop1)
        and unloop3_n = numeric (member "body_iterations_per_prime" unloop3) in
        let loop1_parts = parts ~multiplier:(mul prime_count loop1_n) (member "parts_per_iteration" loop1) in
        let unloop3_parts =
          parts ~multiplier:(mul prime_count unloop3_n) (member "parts_per_body_iteration" unloop3)
          @ parts ~multiplier:prime_count (member "outside_body_per_prime" unloop3)
        in
        let lookup_span = List.find (fun (p : item) -> p.id = "lookup") loop1_parts |> fun p -> p.ns in
        let phaseup_span = List.find (fun (p : item) -> p.id = "phaseup") unloop3_parts |> fun p -> p.ns in
        let nested name label charges =
          let row = find_loop name in
          reconcile ~expected:(mul prime_count (span row)) charges;
          partition_json ~id:("g25-" ^ name) ~label ~gap
            ~expected:(mul prime_count (sub (span row) (price_ns row)))
            (charges
            @ [
                item "paper-price-credit" "Credit for the loop's source-price allowance"
                  (Q.neg (mul prime_count (price_ns row)));
              ])
        in
        `Assoc
          [
            ("evidence_kind", member "evidence_kind" op);
            ( "staircase",
              staircase_json ~id:"g25-operation-accounting"
                ~title:"Gidney 2025: current-source prices to the full schedule"
                ~kind:"fixed-schedule accounting, alternative to service-ablation attribution" ~baseline ~full
                ~notes:
                  [
                    "Loop rows replace the same-source family prices with admitted serial contract spans. \
                     Their sum plus outside-prime work closes exactly.";
                    "Nested charged intervals refine their parent; author-price credits are subtracted once. \
                     These percentages are not added to the service-ablation deltas.";
                  ]
                ~sources:(List.map text (Yojson.Safe.Util.to_list (member "source_refs" op)))
                (loop_rows
                @ [ item "outside-prime" "Work outside the prime loop" (sub outside outside_price) ]) );
            ("loop1_detail", nested "loop1" "Loop 1: disjoint clock envelopes" loop1_parts);
            ( "loop1_lookup_detail",
              partition_json ~id:"g25-loop1-lookup"
                ~label:
                  "Gross lookup-envelope charge inside loop 1; source-price credit stays in the enclosing \
                   table"
                ~gap ~expected:lookup_span
                (parts ~multiplier:(mul prime_count loop1_n) (member "lookup_parts_per_iteration" loop1)) );
            ("unloop3_detail", nested "unloop3" "Unloop 3: body plus swaps and cleanup" unloop3_parts);
            ( "unloop3_phaseup_detail",
              partition_json ~id:"g25-unloop3-phaseup"
                ~label:
                  "Gross phaseup-envelope charge inside unloop 3; source-price credit stays in the enclosing \
                   table"
                ~gap ~expected:phaseup_span
                (parts ~multiplier:(mul prime_count unloop3_n)
                   (member "phaseup_parts_per_body_iteration" unloop3)) );
          ]
  in
  `Assoc
    [
      ("evidence_kind", `String "ordered recompiled and resource-validated service counterfactuals");
      ("baseline", quantity baseline);
      ("full", quantity full);
      ("gap", quantity gap);
      ( "denominator",
        `String
          "current full source schedule minus the same source charged at the paper's three operation-family \
           prices" );
      ( "notes",
        `List
          (List.map
             (fun x -> `String x)
             [
               "The source-price replay retains all-taken fixups and current call counts; all work outside \
                the three priced families is free. It is not the paper's expected-tally model.";
               "Each service delta compares consecutive points of this fixed-order chain. Interactions are \
                assigned in that order, not summed from independent experiments.";
               "The remaining excess includes encoded operations, source and compiler choices, and services \
                that were not ablated. No attribution to a specific mechanism is inferred from that \
                remainder.";
               "Resource admission does not establish semantic validity of every compiler transformation or \
                the source-price abstraction.";
             ]) );
      ("source_price", price);
      ("points", `List runs);
      ("operation_accounting", operation_accounting);
      ("rejected_runs", member "rejected_runs" observation);
      ("removals", `List (List.map (item_json ~gap) rows));
    ]

let cainxu root observation =
  let source = member "source_provenance" observation in
  let current =
    Formalrv_compile.Artifact_io.read_file (Filename.concat root (text (member "source" source)))
    |> String.split_on_char '\r' |> String.concat ""
  in
  if Digest.to_hex (Digest.string current) <> text (member "source_lf_md5" source) then
    failwith "Cain-Xu component source changed";
  let slow = member "baseline" observation and fast = member "fan_literals" observation in
  let input_md5 = member "bytes_md5" (member "inputs" (member "point_and_contract_files" observation)) in
  List.iter
    (fun (point, listing_md5) ->
      List.iter
        (fun key ->
          let report = member key point in
          let provenance = member "provenance" report in
          if
            member "listing_md5" provenance <> `String listing_md5
            || member "inputs_md5" provenance <> input_md5
            || member "machine" report <> member "machine" (member "vm_report" slow)
          then failwith "Cain-Xu paired receipt identity changed")
        [ "vm_report"; "cnot_vm_report" ])
    [ (slow, "4c66734ca720767c0b53f408c514924c"); (fast, "d695ca12cbfc4444f2f06c3f1ee93bad") ];
  let admitted point key =
    let report = member key point in
    if
      text (member "status" report) <> "RESOURCE_VALIDATED"
      || member "full_resource_validation" report <> `Bool true
    then failwith "Cain-Xu component attribution requires resource-admitted points";
    numeric (member "runtime_upper_bound_ns" report)
  in
  let full = admitted slow "vm_report" and baseline = admitted fast "vm_report" in
  let cnot_full = admitted slow "cnot_vm_report" and cnot_fast = admitted fast "cnot_vm_report" in
  let observed key = member key observation in
  let slow_clock = observed "baseline_clock_observations_ns"
  and fast_clock = observed "fan_clock_observations_ns" in
  let intervals clock total =
    let times = List.map numeric (Yojson.Safe.Util.to_list (member "toffoli_boundaries" clock)) in
    if List.length times <> 5 then failwith "expected four component phases";
    ordered_spans ~expected_end:total times
  in
  let slow_phases = intervals slow_clock full and fast_phases = intervals fast_clock baseline in
  checked_equal "slow component phase closure" (sum slow_phases) full;
  checked_equal "fast component phase closure" (sum fast_phases) baseline;
  let labels =
    [
      ("teleport-prefix", "State delivery and teleportation prefix");
      ("fixup-one", "First conditional fixup interval");
      ("fixup-two", "Second conditional fixup interval");
      ("fixup-three", "Third conditional fixup and cleanup interval");
    ]
  in
  let rows =
    List.map2
      (fun (id, label) (old, new_) -> item id label (sub old new_))
      labels
      (List.combine slow_phases fast_phases)
  in
  let gap = sub full baseline in
  let cnot_gap = sub cnot_full cnot_fast in
  let loop clock =
    mul
      (numeric (member "cnot_support_loop_rounds" clock))
      (numeric (member "cnot_support_loop_period" clock))
  in
  let check_cnot_window clock total =
    match List.map numeric (Yojson.Safe.Util.to_list (member "cnot_support_window" clock)) with
    | [ start; finish ] when Q.geq start Q.zero && Q.geq finish start && Q.leq finish total ->
        checked_equal "CNOT support clock window" (sub finish start) (loop clock)
    | _ -> failwith "invalid CNOT support interval"
  in
  check_cnot_window slow_clock cnot_full;
  check_cnot_window fast_clock cnot_fast;
  checked_equal "slow CNOT contract" cnot_full (numeric (member "cnot_contract_span" slow_clock));
  checked_equal "fast CNOT contract" cnot_fast (numeric (member "cnot_contract_span" fast_clock));
  let loop_saving = sub (loop slow_clock) (loop fast_clock) in
  let support_total clock =
    let periods = List.map numeric (Yojson.Safe.Util.to_list (member "fixup_support_loop_periods" clock)) in
    let windows = Yojson.Safe.Util.to_list (member "toffoli_support_windows" clock) in
    let component_end =
      List.hd (List.rev (List.map numeric (Yojson.Safe.Util.to_list (member "toffoli_boundaries" clock))))
    in
    let previous_end = ref Q.zero in
    let spans =
      List.map2
        (fun period window ->
          match List.map numeric (Yojson.Safe.Util.to_list window) with
          | [ start; finish ]
            when Q.geq start !previous_end && Q.geq finish start && Q.leq finish component_end ->
              previous_end := finish;
              let span = sub finish start in
              checked_equal "Toffoli support clock window" span
                (mul (numeric (member "fixup_support_loop_rounds" clock)) period);
              span
          | _ -> failwith "invalid or overlapping Toffoli support intervals")
        periods windows
    in
    sum spans
  in
  let support_saving = sub (support_total slow_clock) (support_total fast_clock) in
  `Assoc
    [
      ("scope", member "scope" observation);
      ("not_comparable_to_paper_total", member "not_comparable_to_paper_total" observation);
      ( "toffoli",
        staircase_json ~id:"cainxu-local-support" ~title:"One LP24 Toffoli: support implementation gap"
          ~kind:"paired same-component compilation and resource validation, with disjoint phase accounting"
          ~baseline ~full
          ~notes:
            [
              "The comparison baseline is the same component compiled with fan-literals. It is not the \
               paper's parallel-operation contract or a whole-program bound.";
              "Only the support-realization option changes. Full and simplified components retain their \
               machine, QEC bodies and conservative branch treatment.";
              "Restoring each phase difference is additive accounting of the paired gap; phase deltas are \
               not separate compiler interventions.";
            ]
          ~sources:
            [
              text (member "source" source);
              "figures/gap_attribution_runs.json: Cain-Xu full VM receipts and structural probe recipe";
            ]
          rows );
      ("toffoli_reduction_percent_of_original_time", number (percent ~denominator:full gap));
      ( "toffoli_support_partition",
        partition_json ~id:"cainxu-toffoli-support"
          ~label:"Alternative partition of the same Toffoli gap by support windows" ~gap ~expected:gap
          [
            item "three-support-loops" "Three disjoint 24-round fixup support windows" support_saving;
            item "other-intervals" "Other changed intervals" (sub gap support_saving);
          ] );
      ( "phase_observations",
        `List
          (List.map2
             (fun (id, label) (old, new_) ->
               `Assoc
                 [
                   ("id", `String id);
                   ("label", `String label);
                   ("original", quantity old);
                   ("fan_literals", quantity new_);
                 ])
             labels
             (List.combine slow_phases fast_phases)) );
      ( "cnot",
        `Assoc
          [
            ("original", quantity cnot_full);
            ("fan_literals", quantity cnot_fast);
            ("difference", quantity cnot_gap);
            ("reduction_percent_of_original_time", number (percent ~denominator:cnot_full cnot_gap));
            ("support_loop_original", quantity (loop slow_clock));
            ("support_loop_fan_literals", quantity (loop fast_clock));
            ( "gap_partition",
              partition_json ~id:"cainxu-cnot-support" ~label:"CNOT support-implementation gap" ~gap:cnot_gap
                ~expected:cnot_gap
                [
                  item "support-loop" "24-round support-measurement loop" loop_saving;
                  item "other-intervals" "Other changed intervals" (sub cnot_gap loop_saving);
                ] );
          ] );
    ]

let () =
  if Array.length Sys.argv <> 3 && Array.length Sys.argv <> 4 then
    invalid_arg "usage: export_attribution FORMALRV_ROOT [EXPERIMENTS.json] OUTPUT.json";
  let output = Sys.argv.(Array.length Sys.argv - 1) in
  let extra =
    if Array.length Sys.argv = 4 then
      let observations = Yojson.Safe.from_file Sys.argv.(2) in
      let g25 =
        match member "gidney2025" observations with
        | `Null -> []
        | record -> [ ("gidney2025", gidney2025 Sys.argv.(1) record) ]
      in
      let cx =
        match member "cainxu" observations with
        | `Null -> []
        | record -> [ ("cainxu", cainxu Sys.argv.(1) record) ]
      in
      g25 @ cx
    else []
  in
  let payload =
    `Assoc
      [
        ("schema", `String "gap-attribution-v1");
        ( "qualification",
          `String
            "Percentages refer to explicitly pinned endpoints. Accounting partitions, rescheduled \
             counterfactuals and local examples are separate evidence kinds; they must not be added across \
             kinds." );
        ("ge2021", ge2021 Sys.argv.(1));
      ]
  in
  let payload = match payload with `Assoc fields -> `Assoc (fields @ extra) | _ -> assert false in
  let channel = open_out_bin output in
  Fun.protect
    ~finally:(fun () -> close_out channel)
    (fun () ->
      Yojson.Safe.pretty_to_channel channel payload;
      output_char channel '\n')
