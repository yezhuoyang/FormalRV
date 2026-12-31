open Formalrv_compile

let () =
  try
    let source = ref ""
    and report_path = ref ""
    and output = ref ""
    and materialize = ref false
    and check = ref false
    and scoped_synthesis = ref false
    and ccz_synthesis = ref false
    and expand_qrom = ref false
    and data_axis = ref false
    and frame_unroll = ref 0
    and frame_contracts = ref false
    and frame_entries = ref false
    and frame_loops = ref false
    and frame_families = ref false in
    Arg.parse
      [
        ("--report", Arg.Set_string report_path, "write the transformation report");
        ( "--canon",
          Arg.Unit Canon_emit.enable,
          "spell generated expressions with the existing verified normalizer service" );
        ("-o", Arg.Set_string output, "generated QPPM stage");
        ("--materialize-boundaries", Arg.Set materialize, "retain explicitly reported unresolved Cliffords");
        ( "--scoped-synthesis",
          Arg.Set scoped_synthesis,
          "execute certified rotation words on each private synthesis ancilla" );
        ( "--data-axis-synthesis",
          Arg.Set data_axis,
          "keep each symbolic rotation request on its source data axis, for prepare_qec --opt synth-rotations"
        );
        ( "--external-ccz",
          Arg.Set ccz_synthesis,
          "synthesize recognized CCZ cores on private ancillas using the shared four-T Jones primitive" );
        ( "--expand-qrom",
          Arg.Set expand_qrom,
          "outline one shared depth-10 QROM tree before P6 under the admitted source contract, keeping \
           generic declarations" );
        ( "--frame-unroll",
          Arg.Set_int frame_unroll,
          "N: write out each loop of literal bounds and at most N trips whose body holds a quarter, so the \
           compile-time frame crosses its trips (C-frame; off at 0)" );
        ( "--frame-contracts",
          Arg.Set frame_contracts,
          "each gadget's contract exports the frame it leaves; its callers carry it instead of materializing \
           it at the gadget's exit, when they absorb or cancel it (C-frame; a fixed point over the call \
           graph)" );
        ( "--frame-entries",
          Arg.Set frame_entries,
          "with --frame-contracts: a gadget called under an incoming frame gets a copy conjugated by it (at \
           most 4 a gadget), so the frame crosses the call" );
        ( "--frame-families",
          Arg.Set frame_families,
          "a loop whose trips leave commuting Cliffords on wires affine in its index carries them as one \
           family, and a join whose arms leave different frames carries them selected on its classical \
           selector (C-frame, round 6)" );
        ( "--frame-loops",
          Arg.Set frame_loops,
          "a loop whose body leaves a Clifford of order m <= 8 carries the frame across its trips as a \
           choice on the index mod m; a join whose arms leave the same frame carries it past the join \
           (C-frame)" );
        ("--check", Arg.Set check, "compare the existing generated stage exactly");
      ]
      (fun path -> if !source <> "" then failwith "exactly one source is required" else source := path)
      "prepare_beverland_psspc SOURCE.prog --report REPORT.json [-o OUTPUT.qppm] [--materialize-boundaries] \
       [--scoped-synthesis | --data-axis-synthesis] [--external-ccz] [--expand-qrom] [--frame-unroll N] \
       [--frame-contracts [--frame-entries]] [--frame-loops] [--frame-families] [--canon] [--check]";
    let source = !source and report_path = !report_path in
    if not (Filename.check_suffix source ".prog") then failwith "expected a .prog source";
    if report_path = "" then failwith "--report is required";
    if !data_axis && !scoped_synthesis then
      failwith "--data-axis-synthesis and --scoped-synthesis exclude each other";
    if !output <> "" && not (Filename.check_suffix !output ".qppm") then
      failwith "output must be a .qppm stage";
    let source_before = Artifact_io.read_file source in
    let expanded_before = Progc.load_prog source in
    let target_before = if !output = "" then None else Artifact_io.read_optional !output in
    let result, contents =
      Beverland_psspc.compile ~scoped_synthesis:!scoped_synthesis ~data_axis_synthesis:!data_axis
        ~ccz_synthesis:!ccz_synthesis ~expand_qrom:!expand_qrom ~frame_unroll:!frame_unroll
        ~frame_contracts:!frame_contracts ~frame_entries:!frame_entries ~frame_loops:!frame_loops
        ~frame_families:!frame_families source
    in
    if Progc.load_prog source <> expanded_before then failwith "source include closure changed";
    let fields =
      match Beverland_psspc.report_json result with `Assoc fields -> fields | _ -> assert false
    in
    Yojson.Safe.to_file report_path
      (`Assoc
         ([
            ("authored_source", `String source);
            ("canonical_expression_spelling", `Bool !Canon_emit.enabled);
            ("expanded_source_md5", `String (Verification_scope.digest expanded_before));
            ("generated_qppm_md5", `String (Verification_scope.digest contents));
            ("generated_qppm_bytes", `Int (String.length contents));
          ]
         @ fields));
    Printf.printf
      "External synthesis delegated %d static T sites and %d symbolic rotation sites; compile-time frame \
       pass absorbed %d quarters and materialized %d.\n"
      result.delegated_sites result.synthesis_sites result.frame_report.absorbed
      result.frame_report.materialized;
    if !ccz_synthesis then
      Printf.printf
        "External CCZ synthesis replaced %d static seven-T cores with four-T private-ancilla helpers.\n"
        result.ccz_sites;
    if !expand_qrom then begin
      let total rows = List.fold_left (fun n (_, k) -> n + k) 0 rows in
      Printf.printf
        "Same expanded entry, distinct reachable bodies: %d data quarters before PSSPC, %d after.\n"
        (total (Beverland_psspc.reachable_quarters result.source))
        (total (Beverland_psspc.reachable_quarters result.transformed))
    end;
    let write () =
      if !output <> "" then begin
        if !check then begin
          if target_before <> Some contents then failwith "generated PSSPC stage differs";
          Printf.printf "Exact regeneration passed: %s\n" !output
        end
        else begin
          Artifact_io.replace_if_unchanged ~source_path:source ~source_before ~target_path:!output
            ~target_before ~contents ();
          Printf.printf "Wrote compiler-generated stage: %s\n" !output
        end
      end
    in
    match Beverland_psspc.require_eliminated result with
    | Ok () ->
        write ();
        print_endline "No static data-quarter remainder; synthesis/layout/service obligations are separate."
    | Error message ->
        Printf.eprintf "%s\n" message;
        if !materialize then begin
          write ();
          print_endline "Residual Cliffords are executed; this is not the full paper PSSPC schedule."
        end
        else exit 2
  with error ->
    Printf.eprintf "%s\n" (Refusal.message error);
    exit 1
