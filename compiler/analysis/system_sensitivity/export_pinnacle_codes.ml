open Formalrv_compile

let gadget_report (g : Pinnacle_code.seed_gadget) =
  let ints xs = `List (List.map (fun x -> `Int x) xs) in
  let operators xs = `List (List.map (fun op -> `String (Code.oper_pretty op)) xs) in
  let edges xs = `List (List.map (fun (u, v) -> ints [ u; v ]) xs) in
  let frame = Pinnacle_code.split_frame g in
  Pinnacle_code.check_split_frame g frame;
  let physical = Pinnacle_code.seed_measurement ~name:"pinnacleSeedMeasurement" ~rounds:(g.code.d + 2) g in
  let checked_rows = Pinnacle_code.check_seed_measurement ~rounds:(g.code.d + 2) g physical in
  let ps p =
    Code.oper_of_word
      (String.init g.code.n (fun q ->
           match Surgery_generator.letter_at p q with
           | None -> 'I'
           | Some Qppm_ast.X -> 'X'
           | Some Qppm_ast.Y -> 'Y'
           | Some Qppm_ast.Z -> 'Z'))
  in
  `Assoc
    [
      ("parent_code", `String g.code.name);
      ("seed", `String (Code.oper_pretty g.seed));
      ("vertex_to_parent_data", ints (Array.to_list g.vertices));
      ("base_check_edges", `List (List.map (fun (j, (u, v)) -> ints [ j; u; v ]) g.base_edges));
      ("our_augmentation_and_bridge_edges", edges g.extra_edges);
      ("all_edges", edges g.edges);
      ("data_qubits_including_edges", `Int g.data_qubits);
      ("physical_qubits_including_parent_and_checks", `Int g.physical_qubits);
      ("parent_checks", operators g.parent_checks);
      ("vertex_checks", operators g.vertex_checks);
      ("gauge_checks", operators g.gauge_checks);
      ("split_preserved_logical_rows", operators (List.map ps frame.preserved));
      ("split_readout_edge_masks", `List (List.map ints frame.readout_masks));
      ("split_correction_per_edge_outcome", operators (List.map ps frame.corrections));
      ( "checked",
        `List
          (List.map
             (fun s -> `String s)
             [
               "commuting signed checks";
               "merged stabilizer rank";
               "exact target parity";
               "no additional measured logical information";
               "parent codespace and logical split recovery on cycle-compatible readouts";
             ]) );
      ( "physical_extraction_ir",
        `String (Sysc_ir.unit_pretty (Pinnacle_code.extraction_round ~name:"pinnacleSeedRound" g)) );
      ("physical_measurement_ir", `String (Sysc_ir.unit_pretty physical));
      ("C2_physical_check_circuits_validated", `Int checked_rows);
      ( "physical_protocol_readback",
        `String
          "fresh edge initialization, repeated checks, decoder input bands, last-round target parity, \
           complete Z split and physical Pauli recovery" );
      ("decoder_and_fault_tolerant_ordering_obligations_discharged", `Bool false);
    ]

let export_gadgets path blocks =
  let rows =
    List.map
      (fun distance ->
        let c = Pinnacle.code distance in
        let block = List.find (fun (b : Code.block) -> b.d = distance) blocks in
        let seeds = Option.get (Pinnacle_code.sparse_seeds c) in
        let gadgets =
          List.map
            (fun (name, seed) ->
              let g = Pinnacle_code.make_seed_gadget c block seed in
              Pinnacle_code.check_seed_gadget g;
              (name, g))
            [ ("X_L", seeds.xl); ("Z_L", seeds.zl); ("X_R", seeds.xr); ("Z_R", seeds.zr) ]
        in
        let left = List.assoc "X_L" gadgets in
        let bridge = Pinnacle_code.make_bridge left left in
        Pinnacle_code.check_bridge bridge;
        `Assoc
          [
            ("code", `String block.name);
            ("single_seed_expansion", `String "all graph cuts checked exactly; boundary >= smaller side");
            ("single_seed_checks_per_graph", `Int ((1 lsl (Array.length left.vertices - 1)) - 1));
            ("seed_gadgets", `Assoc (List.map (fun (name, g) -> (name, gadget_report g)) gadgets));
            ("same_width_disjoint_XL_bridge", gadget_report bridge.joined);
            ("bridge_expansion", `String "checked component expansion and exact perfect-matching composition");
            ( "additional_bridge_physical_qubits",
              `Int (bridge.joined.physical_qubits - (2 * left.physical_qubits)) );
          ])
      [ 10; 16; 24 ]
  in
  Yojson.Safe.to_file path
    (`Assoc
       [
         ("source", `String "https://arxiv.org/html/2511.15989v1; Sections II.1-II.2, Table 1 and Appendix A");
         ("architecture_source", `String "https://arxiv.org/html/2602.11457v2; Section V and Table I");
         ( "augmentation_provenance",
           `String
             "The source supplies added-edge budgets but no added-edge lists. These are our deterministic \
              searched witnesses, independently checked against every cut, within those budgets." );
         ( "scope",
           `String
             "Finite sparse seed, disjoint same-width bridge, split-frame and physical extraction \
              components. This is neither a complete QEC program nor a sysprog or VM verdict." );
         ( "not_established",
           `List
             (List.map
                (fun s -> `String s)
                [
                  "code distance";
                  "hook-safe circuit ordering and noisy logical failure rate";
                  "decoder implementation and service timing";
                  "overlapping multi-seed gadgets inside one block";
                  "complete memory-port and magic-engine protocol";
                  "full RSA schedule or resource bound";
                ]) );
         ("codes", `List rows);
       ])

let () =
  if Array.length Sys.argv = 4 && Sys.argv.(1) = "--sparse-providers" then begin
    let family = Pinnacle.code (int_of_string Sys.argv.(2)) in
    let text, providers = Pinnacle_seeds.declared_seed_catalog ~blocks:(Pinnacle_code.all ()) family in
    Artifact_io.write_file Sys.argv.(3) text;
    Printf.printf
      "Wrote %d exact declared X/Z sparse providers for GB%d; full-source coverage and machine admission \
       remain separate\n"
      (List.length providers) family.n;
    exit 0
  end;
  if Array.length Sys.argv <> 3 && Array.length Sys.argv <> 4 then begin
    prerr_endline
      "usage: export_pinnacle_codes CATALOG.codes REPORT.json [GADGETS.json]\n\
      \       export_pinnacle_codes --sparse-providers DISTANCE CATALOG.codes";
    exit 2
  end;
  let blocks = Pinnacle_code.all () in
  let text = Pinnacle_code.checked_catalog blocks in
  Artifact_io.write_file Sys.argv.(1) text;
  let rows =
    List.map2
      (fun (seed : Pinnacle.code) (block : Code.block) ->
        `Assoc
          [
            ("name", `String block.name);
            ("n", `Int block.n);
            ("k", `Int block.k);
            ("stated_distance", `Int block.d);
            ("lift", `Int seed.lift);
            ("A", `List (List.map (fun x -> `Int x) seed.a));
            ("B", `List (List.map (fun x -> `Int x) seed.b));
            ("check_rows", `Int (List.length block.stabs));
            ("symplectic_rank", `Int (Code.symplectic_rank block.n block.stabs));
            ("logical_X_rows", `Int (List.length block.log_x));
            ("logical_Z_rows", `Int (List.length block.log_z));
            ("existing_code_check_wf", `Bool (Code.check_wf block).wf_ok);
            ("sparse_seed_basis", `Bool (Pinnacle_code.sparse_seeds seed <> None));
            ("logical_sector_order", `String "L labels 0..k/2-1, R labels k/2..k-1 for sparse codes");
            ( "seed_orbits",
              match Pinnacle_code.sparse_seeds seed with
              | None -> `Null
              | Some seeds ->
                  `List
                    (List.map
                       (fun (name, op) ->
                         `Assoc
                           [
                             ("name", `String name);
                             ("support", `List (List.map (fun q -> `Int q) (Code.support op)));
                             ( "shift_to_logical_coordinates",
                               `List
                                 (List.map
                                    (fun (_, shifted) ->
                                      `Int (Pinnacle_code.logical_coordinates block shifted))
                                    (Pinnacle_code.orbit seed op)) );
                           ])
                       [ ("X_L", seeds.xl); ("Z_L", seeds.zl); ("X_R", seeds.xr); ("Z_R", seeds.zr) ]) );
          ])
      Pinnacle.codes blocks
  in
  Yojson.Safe.to_file Sys.argv.(2)
    (`Assoc
       [
         ("source", `String "https://arxiv.org/html/2602.11457v2");
         ("source_locators", `String "Table I; Eqs. (gb-sx, gb-sz), Section V.1");
         ( "artifact",
           `String "existing QEC codes declaration syntax; declarations-only catalog, not a program stage" );
         ("sector_indices", `String "L_j=j; R_j=lift+j; stabilizers ordered all X_j then all Z_j");
         ( "basis",
           `String
             "d6/10/16/24: paired representatives from the four published cyclic seed orbits, with L then R \
              logical sectors. d4: deterministic algebraic basis; no sparse seeds supplied in the cited \
              appendix." );
         ("seed_source", `String "https://arxiv.org/html/2511.15989v1#A1; Appendix A");
         ( "validation",
           `String
             "existing Code.check_wf on all declarations; exact roundtrip through the existing shared \
              QEC/QPPM codes parser" );
         ("distance_proved", `Bool false);
         ("physical_schedule_or_full_paper_audit", `Bool false);
         ( "limitations",
           `List
             (List.map
                (fun s -> `String s)
                [
                  "Distance is a stated paper parameter; rank and commutation do not establish distance.";
                  "Sparse seed orbit completeness and paired logical basis are checked. Gadget expansion, \
                   bridges, noisy extraction and decoder performance are not established by this catalog.";
                  "These are finite code declarations, not a VM resource verdict or a full RSA program.";
                ]) );
         ("codes", `List rows);
       ]);
  if Array.length Sys.argv = 4 then export_gadgets Sys.argv.(3) blocks;
  Printf.printf "Wrote and parser-checked all five Pinnacle finite code declarations\n"
