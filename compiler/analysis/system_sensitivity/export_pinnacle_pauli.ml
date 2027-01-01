open Formalrv_compile

let strings xs = `List (List.map (fun s -> `String s) xs)
let expression e = `String (Prog.pretty e)

let record (s : Qppm_ast.csite) =
  `Assoc [ ("register", `String (Qppm_ast.creg_pretty s.creg)); ("index", expression s.cidx) ]

let factor (f : Qppm_ast.pfactor) =
  `Assoc
    [
      ("register", `String (Qppm_ast.preg_pretty f.reg));
      ("index", expression f.qubit);
      ("axis", `String (Qppm_ast.pkind_pretty f.kind));
      ("selector", match f.sel with None -> `Null | Some s -> record s);
    ]

let counts xs = `Assoc (List.map (fun (k, n) -> (k, `Int n)) xs)

let source_frontier path text file (frontier : Pinnacle_symbolic.measurement_frontier) =
  let count requirement =
    List.fold_left
      (fun n (s : Pinnacle_symbolic.measurement_site) ->
        n + if List.mem requirement s.requirements then 1 else 0)
      0 frontier.measurements
  in
  let requirements =
    List.concat_map (fun (s : Pinnacle_symbolic.measurement_site) -> s.requirements) frontier.measurements
    |> List.sort_uniq compare
  in
  let measured = List.length frontier.measurements in
  let census = Qppm_ast.census_file file in
  if measured <> census.c_measp then
    failwith "Pinnacle full-stage measurement inventory disagrees with AST census";
  `Assoc
    [
      ("program", `String path);
      ("program_joined_bytes", `Int (String.length text));
      ("program_joined_md5", `String (Digest.to_hex (Digest.string text)));
      ( "scope",
        `String
          "Every parsed declaration and program body, both parameter branches, every loop body once; call \
           graph is syntactic. Counts are static AST sites, not dynamic operations, logical cost, physical \
           coverage or a VM result." );
      ("program_parameters", strings file.Qppm_ast.params);
      ("source_witness", match file.witness_decl with None -> `Null | Some xs -> counts xs);
      ("source_data_width", match file.prog_qubits with None -> `Null | Some e -> expression e);
      ("source_record_width", match file.prog_bits with None -> `Null | Some e -> expression e);
      ("all_ast_nodes_by_constructor", counts frontier.nodes);
      ("measp_sites", `Int measured);
      ("independent_ast_census_measp_sites", `Int census.c_measp);
      ("requirements_by_measp_site", counts (List.map (fun r -> (r, count r)) requirements));
      ("syntactically_reachable_units", strings frontier.reachable_units);
      ("missing_reachable_callees", strings frontier.missing_callees);
      ( "units",
        `List
          (List.map
             (fun (g : Qppm_ast.gadget) ->
               `Assoc
                 [
                   ("name", `String g.gname);
                   ("parameters", strings g.gparams);
                   ("syntactically_reachable", `Bool (List.mem g.gname frontier.reachable_units));
                   ( "measp_sites",
                     `Int
                       (List.fold_left
                          (fun n (s : Pinnacle_symbolic.measurement_site) ->
                            n + if s.owner = g.gname then 1 else 0)
                          0 frontier.measurements) );
                 ])
             file.gadgets) );
      ( "measurements",
        `List
          (List.map
             (fun (s : Pinnacle_symbolic.measurement_site) ->
               `Assoc
                 [
                   ("unit", `String s.owner);
                   ("preorder_node", `Int s.ordinal);
                   ("enclosing_controls", strings s.context);
                   ("factors", `List (List.map factor s.factors));
                   ("destination", record s.destination);
                   ("requirements", strings s.requirements);
                 ])
             frontier.measurements) );
      ( "calls",
        `List
          (List.map
             (fun (c : Pinnacle_symbolic.call_site) ->
               `Assoc
                 [
                   ("caller", `String c.caller);
                   ("preorder_node", `Int c.call_ordinal);
                   ("enclosing_controls", strings c.call_context);
                   ("callee", `String c.callee);
                   ("arguments", `List (List.map expression c.arguments));
                   ( "data_map",
                     match c.map with
                     | Qppm_ast.MapId -> `Assoc [ ("kind", `String "identity") ]
                     | Qppm_ast.MapShift e -> `Assoc [ ("kind", `String "shift"); ("offset", expression e) ]
                   );
                 ])
             frontier.calls) );
      ( "unsupported_full_program_obligations",
        strings
          [
            "Logical Q/Anc locations need an explicit architecture allocation; none is inferred by this \
             inventory";
            "Symbolic single-data Pauli measurements/frames can use explicit Code_layout family bindings; \
             full-stage bindings, selected factors and symbolic Anc/engine placement remain unresolved";
            "Nonconsecutive active blocks need a disclosed transport/bridge protocol";
            "The whole workload is not composed into a GB physical program; the Jones component emitter \
             handles its Y preparations, measurements, frames and guards under explicit entry conditions";
            "Resident shared-block engine and memory access protocols are not implemented by detached \
             encoded-state factory contracts";
            "No complete paper machine services, noisy decoder or circuit-level fault-tolerance certificate \
             are supplied";
          ] );
      ("complete_physical_program", `Bool false);
      ("resource_vm_verdict", `Null);
    ]

let source_jones_contract path text file =
  let g =
    match Qppm_ast.find_gadget file Jones_toffoli.helper_name with
    | Some g -> g
    | None -> invalid_arg "Pinnacle source has no Jones helper"
  in
  let contract = Pinnacle_jones.jones_preloaded_contract g in
  `Assoc
    [
      ("program", `String path);
      ("program_joined_md5", `String (Digest.to_hex (Digest.string text)));
      ("gadget", `String g.gname);
      ("parameters", strings g.gparams);
      ("source_yplus_preparations", `Int contract.y_preparations);
      ("source_t_preparation_cells", `List (List.map (fun i -> `Int i) contract.t_inputs));
      ("source_measurements", `Int contract.source_measurements);
      ("source_frames", `Int contract.source_frames);
      ("source_record_guards", `Int contract.source_guards);
      ("private_record_width", `Int contract.private_record_width);
      ( "source_admission",
        strings
          [
            "Every source operation belongs to the supported \
             preparation/measurement/frame/positive-record-guard sequence";
            "Every private record read is dominated by its unique source measurement";
            "Every Anc use is dominated by source preparation";
            "Every supplied T reset is unconditional and the first use of its distinct source cell";
          ] );
      ("physical_emitter", `String "Pinnacle_jones.lower_jones_call");
      ( "required_entry_conditions",
        strings
          [
            "Explicit natural call arguments and source data-map shift, with distinct data operands";
            "Explicit injective Q/Anc-cell allocation to actual GB logical labels; every measurement has \
             contiguous active blocks";
            "Allocated parent GB blocks are in their codespaces";
            "Exactly the listed source T cells initially contain independent logical |T> states; their \
             preparation and idle maintenance are external obligations";
            "Ideal cycle-compatible decoded check outcomes; no noisy-decoder or extraction fault-tolerance \
             theorem";
          ] );
      ( "lowering",
        `String
          "YPlus is measured logical Y followed by a conditional logical X correction; Pauli frames use the \
           declared normalizer; source guards and privately scoped M cells are retained; each physical \
           protocol uses fresh quantum and record group names" );
      ("paper_placement_supplied", `Bool false);
      ("magic_engine_implemented", `Bool false);
      ( "scope",
        `String
          "Source-linked conditional helper interface. Executable allocation examples remain compiler \
           regressions; this report supplies no synthetic paper layout, machine timing, full QEC stage or VM \
           verdict." );
    ]

let source_readout path text (frontier : Pinnacle_symbolic.measurement_frontier) =
  let site =
    match
      List.find_opt
        (fun (s : Pinnacle_symbolic.measurement_site) ->
          s.owner = "gQftStage" && s.factors <> []
          && List.for_all (fun (f : Qppm_ast.pfactor) -> f.reg = Qppm_ast.Q && f.sel = None) s.factors)
        frontier.measurements
    with
    | Some s -> s
    | None -> invalid_arg "Pinnacle gQftStage has no direct data readout"
  in
  let source = Qppm_ast.MeasP (site.factors, site.destination) in
  let bindings = [ ("base", 7); ("k", 0) ] in
  let grounded = List.fold_left (fun p (v, n) -> Grid_layers.subst_ast v (Gexpr.Lit n) p) source bindings in
  let t, unit_, rows =
    Pinnacle_symbolic.lower_measp ~name:"PinnacleReadoutMeasurement" ~rounds:26 ~logical_base:7
      ~physical_base:0 ~blocks:1 (Pinnacle.code 24) grounded
  in
  `Assoc
    [
      ("program", `String path);
      ("program_joined_md5", `String (Digest.to_hex (Digest.string text)));
      ("gadget", `String site.owner);
      ("preorder_node", `Int site.ordinal);
      ("enclosing_controls", strings site.context);
      ("grounding", `Assoc (List.map (fun (v, n) -> (v, `Int n)) bindings));
      ("source_destination", record site.destination);
      ("physical_helper_formals", strings unit_.uformals);
      ( "scope",
        `String
          "Actual data-readout MeasP node only, with quantum placement grounded and symbolic record \
           destination retained; surrounding Clifford preparation, record guards and complete program are \
           not lowered by this receipt" );
      ("logical_operator", `String (Code.oper_pretty t.logical));
      ("checked_physical_rows", `Int rows);
      ("physical_unit", `String (Sysc_ir.unit_pretty unit_));
    ]

let source_symbolic_contract path text file (frontier : Pinnacle_symbolic.measurement_frontier) =
  let call =
    List.find
      (fun (s : Pinnacle_symbolic.call_site) -> s.caller = "program" && s.callee = "mzDescending")
      frontier.calls
  in
  let body =
    Pinnacle_symbolic.bind_symbolic_call file (Qppm_ast.Call (call.callee, call.arguments, call.map))
  in
  let census = Qppm_ast.census Qppm_ast.census_zero body in
  `Assoc
    [
      ("program", `String path);
      ("program_joined_md5", `String (Digest.to_hex (Digest.string text)));
      ("gadget", `String call.callee);
      ("caller", `String call.caller);
      ("actual_arguments", `List (List.map expression call.arguments));
      ("actual_map", `String (Qppm_ast.map_pretty call.map));
      ( "bound_source_static_counts",
        counts
          [ ("measurements", census.c_measp); ("frames", census.c_framep); ("record_guards", census.c_cond) ]
      );
      ("physical_emitter", `String "Pinnacle_symbolic.bind_symbolic_call / lower_symbolic_data");
      ( "lowering",
        strings
          [
            "Existing L3 desugaring and L4 Code_layout.resolve select a family, block quotient and logical \
             residue under the explicit requires contract";
            "Every modulo-k residue selects its own C2-checked GB physical measurement template; frames \
             reuse the declared-normalizer helper";
            "The entire actual source loop, symbolic physical block base, source C destination and \
             measured-outcome X correction remain in System IR";
            "Both symbolic parameter branches and positive measured-outcome guards are preserved; \
             helper-private groups are allocated by existing C4/P5";
          ] );
      ( "required_entry_conditions",
        strings
          [
            "Caller supplies actual GB families, logical ranges and physical family bases; no paper \
             allocation is inferred";
            "The exact supplied requires contract must establish nonempty logical ranges, source membership, \
             nonnegative physical bases and disjoint physical family spans";
            "Input parent blocks are in their codespaces, source C records are in bounds, and decoding \
             returns ideal cycle-compatible outcomes";
          ] );
      ( "explicit_refusals",
        strings
          [
            "Unproved family membership or physical overlap; captured layout/call parameters; nonidentity \
             call maps";
            "Record-selected factors; symbolic Anc/engine placement; private M records without a scoped \
             placement";
            "Joint products, preparations, rotations, nested calls and unsupported controls in this symbolic \
             data route";
          ] );
      ( "regression_scope",
        `String
          "Complete retained mzDescending caller body on actual GB254, 14 exhaustive residue templates, \
           block-boundary and source-record checks, existing C4/P5; exact run output is in \
           Resource/Reports/PhysicalTests.log" );
      ("paper_placement_supplied", `Bool false);
      ("complete_physical_program", `Bool false);
      ("resource_vm_verdict", `Null);
    ]

let () =
  if Array.length Sys.argv <> 2 && Array.length Sys.argv <> 3 then
    invalid_arg "export_pinnacle_pauli OUTPUT.json [PINNACLE.qppm]";
  let frontier, readout, jones, symbolic =
    if Array.length Sys.argv = 3 then begin
      let path = Sys.argv.(2) in
      let text = Artifact_io.read_file path in
      let file = Qppm_parse.parse_file text in
      let frontier = Pinnacle_symbolic.measurement_frontier file in
      ( source_frontier path text file frontier,
        source_readout path text frontier,
        source_jones_contract path text file,
        source_symbolic_contract path text file frontier )
    end
    else (`Null, `Null, `Null, `Null)
  in
  let cases =
    List.map
      (fun distance ->
        let c = Pinnacle.code distance in
        let logical = { Code.negative = true; sites = [ (0, Code.PY); (c.k / 2, Code.PY) ] } in
        let t = Pinnacle_pauli.make c logical in
        let unit_, rows =
          Pinnacle_placement.measurement ~name:("PinnacleGB" ^ string_of_int c.n ^ "MixedPauli") ~rounds:2 t
        in
        `Assoc
          [
            ("distance", `Int distance);
            ("logical_operator", `String (Code.oper_pretty logical));
            ("seed_gadgets", `Int (List.length t.components));
            ("physical_qubits_with_parent_checks", `Int t.gadget.physical_qubits);
            ("physical_check_rows_verified_by_C2", `Int rows);
            ("merged_vertices", `Int (Array.length t.gadget.vertices));
            ("edge_data_qubits", `Int (List.length t.gadget.edges));
            ("logical_parity_and_parent_codespace_and_spectators", `Bool true);
            ( "distance_thresholded_cut_bound",
              `String
                "Every cut has boundary >= min(side size, complement size, parent distance), by checked \
                 cyclic graph transport, finite chain-size dynamic programming and contraction" );
            ("distance_preservation_of_composed_graph", `String "not certified");
            ("physical_unit", `String (Sysc_ir.unit_pretty unit_));
          ])
      [ 10; 16; 24 ]
  in
  let json =
    `Assoc
      [
        ("schema", `String "pinnacle-arbitrary-pauli-v4");
        ("source", `String "arXiv:2511.15989v1 II.2.2 and arXiv:2602.11457v2 processing blocks");
        ( "scope",
          `String
            "Existing physical IR, ideal codespace input, cycle-compatible decoded readouts; no \
             circuit-noise, real-time decoder, complete engine, full-program or VM theorem" );
        ( "bridge_topology",
          `String
            "Explicit chain implementation of the paper's bridging/merging recipe: one perfect matching \
             between adjacent seed gadgets; overlaps contracted after bridging; parallel edges and loops \
             retained" );
        ("actual_source_frontier", frontier);
        ("actual_source_readout", readout);
        ("actual_jones_helper_contract", jones);
        ("actual_symbolic_data_contract", symbolic);
        ("cases", `List cases);
      ]
  in
  let out = open_out_bin Sys.argv.(1) in
  Yojson.Safe.pretty_to_channel out json;
  output_char out '\n';
  close_out out
