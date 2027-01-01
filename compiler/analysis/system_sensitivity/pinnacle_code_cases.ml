open Formalrv_compile

let require name condition = if not condition then failwith name

let compiler_fixture_machine =
  "machine { qubits: 10000 total, factories: 1 total, max_parallel_gates: 64 total, decoders: 4 total, \
   classical_data_bandwidth: 8192 bits/us, qubit_routing_bandwidth: 1024 qubits/us, ancilla_bandwidth: 1024 \
   qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: \
   1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }"

let () =
  let blocks = Pinnacle_code.all () in
  let catalog = Pinnacle_code.checked_catalog blocks in
  require "declarations only, with no program comments" (not (String.contains catalog '#'));
  require "all five paper dimensions"
    (List.map (fun (c : Code.block) -> (c.n, c.k, c.d)) blocks
    = [ (30, 8, 4); (62, 10, 6); (126, 12, 10); (254, 14, 16); (510, 16, 24) ]);
  List.iter2
    (fun (seed : Pinnacle.code) (block : Code.block) ->
      require "all redundant paper check rows retained" (List.length block.stabs = seed.n);
      require "every paper stabilizer has weight six"
        (List.for_all (fun op -> List.length (Code.support op) = 6) block.stabs);
      (* These supports are transcribed separately from Eqs. (gb-sx, gb-sz),
       fixing the L/R sector and inverse-shift convention. *)
      let x0 = List.hd block.stabs and z0 = List.nth block.stabs seed.lift in
      let expected_x = List.sort compare (seed.a @ List.map (( + ) seed.lift) seed.b) in
      let expected_z =
        List.sort compare
          (List.map (fun b -> (seed.lift - b) mod seed.lift) seed.b
          @ List.map (fun a -> seed.lift + ((seed.lift - a) mod seed.lift)) seed.a)
      in
      require "paper X0" (Code.support x0 = expected_x);
      require "paper Z0 inverse convention" (Code.support z0 = expected_z);
      require "check rank fixes complete dimension"
        (Code.symplectic_rank block.n block.stabs = block.n - block.k);
      (* The existing admission checker must detect a deliberately broken
       complete basis, not just accept our generated one. *)
      let bad = { block with log_z = List.tl block.log_z @ [ List.hd block.log_z ] } in
      require "permuted dual basis is rejected" (not (Code.check_wf bad).wf_ok);
      let bad_dimension = { block with k = block.k + 1 } in
      require "incorrect dimension is rejected" (not (Code.check_wf bad_dimension).wf_ok))
    Pinnacle.codes blocks;
  List.iter2
    (fun (c : Pinnacle.code) (block : Code.block) ->
      match Pinnacle_code.sparse_seeds c with
      | None -> require "only d4 lacks a published seed set" (c.distance = 4)
      | Some seeds ->
          let half = c.k / 2 in
          let expected_weight = if c.distance = 24 then 26 else c.distance in
          let seed_rows =
            [
              (true, false, seeds.xl);
              (false, false, seeds.zl);
              (true, true, seeds.xr);
              (false, true, seeds.zr);
            ]
          in
          List.iter
            (fun (x_axis, right, seed) ->
              require "published seed weight" (List.length (Code.support seed) = expected_weight);
              require "published seed is a normalizer row" (List.for_all (Code.commutes seed) block.stabs);
              let shift = (if x_axis then 0 else c.k) + if right then half else 0 in
              let coordinates =
                List.map
                  (fun (_, op) -> Pinnacle_code.logical_coordinates block op)
                  (Pinnacle_code.orbit c seed)
                |> List.sort_uniq compare
              in
              require "every nonidentity sector Pauli has exactly one cyclic representative"
                (coordinates = List.init c.lift (fun mask -> (mask + 1) lsl shift));
              require "identity requires no gadget"
                (Pinnacle_code.sector_representative c block ~x_axis ~right ~mask:0 = None);
              List.iter
                (fun mask ->
                  match Pinnacle_code.sector_representative c block ~x_axis ~right ~mask with
                  | None -> failwith "nonzero sector mask produced no measurement"
                  | Some (amount, op) ->
                      require "selected representative preserves full physical support"
                        (op = Pinnacle_code.cyclic_shift c amount seed);
                      require "selected representative has requested logical class"
                        (Pinnacle_code.logical_coordinates block op = mask lsl shift))
                [ 1; 1 lsl (half - 1); c.lift ])
            seed_rows;
          List.iteri
            (fun j check ->
              let next = (j / c.lift * c.lift) + ((j + 1) mod c.lift) in
              require "cyclic physical shift is a check automorphism"
                (Pinnacle_code.cyclic_shift c 1 check = List.nth block.stabs next))
            block.stabs;
          let broken = { seeds.xl with sites = List.tl seeds.xl.sites } in
          require "one-site seed corruption is detected"
            (not (List.for_all (Code.commutes broken) block.stabs)))
    Pinnacle.codes blocks;
  Printf.printf
    "Pinnacle codes: five stabilizer families, four published sparse seed sets, complete sector orbits, \
     paired bases, parser roundtrip and negative controls passed\n\
     %!";
  if Array.exists (( = ) "--providers") Sys.argv then begin
    let family = Pinnacle.code 16 in
    let catalog, providers = Pinnacle_pauli.declared_seed_catalog family in
    let codes, declarations = Qec_text_input.parse_catalog catalog in
    require "actual GB254 catalog has all declared single X/Z providers"
      (List.length providers = 28 && List.length declarations = 56);
    let code = List.hd codes in
    let w, g =
      Pinnacle_pauli.declared_seed_provider ~name:"PinnacleGB254SeedZ0" family ~axis:Qppm_ast.Z ~logical:0
    in
    let graph =
      match Qec_surgery_certificate.graph_of_part codes w.part with
      | Some graph -> graph
      | None -> failwith "actual sparse graph provider was not admitted"
    in
    require "actual GB254 sparse provider keeps all 283 extraction rows"
      (Array.length graph.gd_base = 254
      && Array.length graph.gd_new = 16
      && Array.length graph.gd_cycles = 13
      && w.part.pancilla = 28);
    let same_rows xs ys =
      List.length xs = List.length ys
      && List.for_all2
           (fun a b ->
             Surgery_algebra.equal
               (Surgery_algebra.of_oper g.data_qubits a)
               (Surgery_algebra.of_oper g.data_qubits b))
           xs ys
    in
    require "production descriptor agrees with actual parent, vertex and cycle checks"
      (same_rows (Array.to_list graph.gd_base) g.parent_checks
      && same_rows (Array.to_list graph.gd_new) g.vertex_checks
      && same_rows (Array.to_list graph.gd_cycles) g.gauge_checks);
    let frame = Pinnacle_code.split_frame g in
    Pinnacle_code.check_split_frame g frame;
    require "production recovery agrees with the checked actual seed"
      (same_rows (Array.to_list graph.gd_recovery)
         (List.map (Pinnacle_pauli.oper_of_pauli code.n) frame.corrections));
    let input = Qppm_parse.parse_file "program[q: 14, c: 0]:\n  measure Z q[0] -> m[0]\n" in
    let input = { input with Qppm_ast.codes_decl = codes } in
    let lower ~quiet:_ =
      Qec_lowering.compile_with (Qec_lowering.R1 "actual sparse provider test") code input
    in
    let prior = !(Optional_passes.merge_windows.cell) in
    let lowered, log =
      Fun.protect
        ~finally:(fun () -> Optional_passes.merge_windows.cell := prior)
        (fun () ->
          Optional_passes.merge_windows.cell := true;
          Surgery_windows_pass.lower_with_windows ~lower ~syms:declarations)
    in
    let qec = Qec_text_input.parse (Qec_print.render lowered.Rules1.file) in
    require "actual provider source reaches admitted QEC through the shared pass"
      (Qec_surgery_certificate.validate qec = Ok ());
    let spec_text =
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 10000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"
    in
    let out =
      Sysc.compile ~maintain:false ~keep_ir:false ~opts:[]
        ~machine:(Sysc_machine.of_text compiler_fixture_machine)
        ~spec_text qec
    in
    require "actual sparse provider physical rows pass the existing C2 checker"
      (List.exists
         (fun line -> String.starts_with ~prefix:"C2 surgery windows: 283 emitted rows" line)
         out.Compile_output.report);
    List.iter print_endline log;
    Printf.printf
      "Pinnacle GB254: 28 exact X/Z providers roundtrip; actual Z0 reaches production QEC/System with 283 C2 \
       rows; fixture machine only, no full-paper VM verdict\n\
       %!"
  end;
  (match
     Array.to_list Sys.argv |> List.find_index (fun s -> s = "--readout-source" || s = "--cascade-source")
   with
  | None -> ()
  | Some at ->
      if at + 1 >= Array.length Sys.argv then
        invalid_arg "source-helper diagnostic needs the installed Pinnacle.qppm path";
      let cascade = Sys.argv.(at) = "--cascade-source" in
      let helper = if cascade then "cxCascade" else "mzDescending" in
      let source_path = Sys.argv.(at + 1) in
      let source_text = Artifact_io.read_file source_path in
      let source = Qppm_parse.parse_file source_text in
      let frontier = Pinnacle_pauli.measurement_frontier source in
      require "diagnostic helper is called by the actual source"
        (List.exists (fun (s : Pinnacle_pauli.call_site) -> s.callee = helper) frontier.calls);
      let actual = Option.get (Qppm_ast.find_gadget source helper) in
      require "actual helper retains its source formals"
        (actual.gparams
        = if cascade then [ "n"; "cStride"; "cBase"; "tStride"; "tBase" ] else [ "W"; "base"; "stride"; "cb" ]
        );
      let catalog_path =
        Filename.concat (Filename.dirname source_path) "Resource/Inputs/PinnacleCodes.codes"
      in
      let catalog_text = Artifact_io.read_file catalog_path in
      let codes, declarations = Qec_text_input.parse_catalog catalog_text in
      let code = List.find (fun (c : Code.block) -> c.name = "PinnacleGB254") codes in
      (* The body below is only a diagnostic caller. The complete measured
          readout gadget is the parsed source object, never reconstructed here.
          Its fifteen addresses 13..27 cover all residues and cross 13 -> 14.
          A separate wire observes one returned source bit, exercising native
          kept-source-register resolution without forcing compiler state. *)
      let caller =
        Qppm_parse.parse_file
          (if cascade then "program[q: 28, c: 0]:\n  cxCascade(2, 1, 0, 1, 14)\n"
           else
             "params read\n\
              witness read=28\n\
              program[q: 28, c: 43]:\n\
             \  mzDescending(15, 13, 1, 28)\n\
             \  when c[read]:\n\
             \    frame Z q[0]\n")
      in
      let input =
        {
          caller with
          Qppm_ast.gadgets = [ actual ];
          codes_decl = codes;
          code_decl = Some (code.name, code.d);
        }
      in
      require "diagnostic retains the parsed full helper body and signature" (List.hd input.gadgets == actual);
      Printf.printf "Actual %s source diagnostic: %s (MD5 %s); catalog %s (MD5 %s).\n%s\n%!" helper
        source_path
        (Digest.to_hex (Digest.string source_text))
        catalog_path
        (Digest.to_hex (Digest.string catalog_text))
        (if cascade then
           "Caller n=2/cStride=1/cBase=0/tStride=1/tBase=14, q=28/c=0; two disjoint blocks of the declared \
            GB254 family. Helper loop remains symbolic. This component caller does not instantiate the \
            paper's memory/processing layout."
         else
           "Caller W=15/base=13/stride=1/cb=28, q=28/c=43, System point read=28; separate diagnostic \
            observer Z(q0). Helper loop remains symbolic; the diagnostic tests this point, not every value \
            of read.");
      let lower ~quiet:_ =
        let lowered = Qec_lowering.compile code input in
        let file, n = Qec_requires.attach ~source:source_text lowered.Rules1.file in
        require "actual source readout precondition is carried" (n = 1);
        let file =
          Qppm_entry_contract.bind_dimension ~entry:actual.gname
            ~dimension:(Some (Gexpr.Lit (if cascade then 28 else 71)))
            file
        in
        { lowered with Rules1.file }
      in
      let prior = !(Optional_passes.merge_windows.cell) in
      let lowered, log =
        Fun.protect
          ~finally:(fun () -> Optional_passes.merge_windows.cell := prior)
          (fun () ->
            Optional_passes.merge_windows.cell := true;
            Surgery_windows_pass.lower_with_native_windows ~catalog:(codes, declarations) ~lower
              ~syms:declarations)
      in
      List.iter print_endline log;
      let text = Qec_print.render lowered.Rules1.file in
      let qec = Qec_text_input.parse text in
      let readout = List.find (fun (g : Qec_ast.gadget) -> g.gname = actual.gname) qec.gadgets in
      require "complete source helper keeps its symbolic outer loop"
        (match readout.gbody with Qec_ast.ForRange (_, Gexpr.Lit 0, Gexpr.Var _, _) -> true | _ -> false);
      require "actual source graph protocol passes QEC surgery admission"
        (Qec_surgery_certificate.validate qec = Ok ());
      let remaining = (Qec_print.count_file qec).merges in
      require "actual helper preserves the joint-measurement coverage boundary"
        (remaining = if cascade then 3 else 0);
      Printf.printf
        "Actual %s standard QEC passed: %d bytes, MD5 %s; %d serial joint merges retained; full symbolic \
         helper and source caller retained. Starting fixture System compiler.\n\
         %!"
        helper (String.length text)
        (Digest.to_hex (Digest.string text))
        remaining;
      (* Same test-only Y service as entry_contract_cases, with the output
          width fixed by this actual encoded block. This is not a paper input. *)
      let machine_text =
        compiler_fixture_machine
        ^
        if cascade then
          Printf.sprintf
            "\n\
             spec factory_y:\n\
            \  resource { output_qubits: %d total, workspace_qubits: 2 total, latency: 500 ns, gates: 1 \
             total, decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 \
             qubits/us }\n"
            code.n
        else ""
      in
      if cascade then
        Printf.printf
          "Fixture-only Y service: %d output qubits, workspace=2, latency=500ns, gates=1, decoders=1, \
           classical=8bits/us, routing=2qubits/us; these are regression inputs, not published Pinnacle \
           services.\n\
           %!"
          code.n;
      let old_point = !Parameter_point.point in
      let out =
        Fun.protect
          ~finally:(fun () -> Parameter_point.point := old_point)
          (fun () ->
            Parameter_point.point := Some (if cascade then [] else [ ("read", 28) ]);
            Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "derive-contracts" ]
              ~machine:(Sysc_machine.of_text machine_text) ~spec_text:"" qec)
      in
      List.iter print_endline out.Compile_output.report;
      require "actual helper graph rows pass C2"
        (List.exists
           (fun line ->
             String.starts_with
               ~prefix:
                 (if cascade then "C2 surgery windows: 283 emitted rows"
                  else "C2 surgery windows: 3962 emitted rows")
               line)
           out.Compile_output.report);
      (match Array.to_list Sys.argv |> List.find_index (( = ) "--emit-readout-sys") with
      | None -> ()
      | Some at ->
          if at + 1 >= Array.length Sys.argv then invalid_arg "--emit-readout-sys needs a scratch output path";
          let path = Sys.argv.(at + 1) in
          let listing = Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file in
          Artifact_io.write_file path listing;
          Printf.printf "Fixture readout System listing: %s, %d bytes, MD5 %s.\n%!" path
            (String.length listing)
            (Digest.to_hex (Digest.string listing)));
      Printf.printf
        "Actual %s compiled: standard QPPM/QEC/System, %s; retained symbolic helper and original \
         outcome-conditioned corrections. C2/L3/C4/C6 results and any C5/C1 residuals remain exactly as \
         reported above. Existing labeled fixture machine and diagnostic caller only; no all-obligations, \
         paper-machine, full-program VM or whole-paper resource claim.\n\
         %!"
        helper
        (if cascade then "three sparse logical-port singleton protocols; three joint protocols remain serial"
         else "fourteen GB254 residue protocols with source stores"));
  if Array.exists (( = ) "--gadgets") Sys.argv then
    List.iter
      (fun distance ->
        let c = Pinnacle.code distance in
        let block = List.find (fun (b : Code.block) -> b.d = distance) blocks in
        let seeds = Option.get (Pinnacle_code.sparse_seeds c) in
        List.iter
          (fun (name, seed) ->
            let gadget = Pinnacle_code.make_seed_gadget c block seed in
            Pinnacle_code.check_seed_gadget gadget;
            let frame = Pinnacle_code.split_frame gadget in
            Pinnacle_code.check_split_frame gadget frame;
            let changed = ref false in
            let masks =
              List.map
                (fun mask ->
                  match mask with
                  | _ :: rest when not !changed ->
                      changed := true;
                      rest
                  | _ -> mask)
                frame.readout_masks
            in
            require "a split frame has nontrivial signs" !changed;
            require "wrong split correction sign is rejected"
              (try
                 Pinnacle_code.check_split_frame gadget { frame with readout_masks = masks };
                 false
               with Invalid_argument _ -> true);
            require "paper seed gadget physical footprint" (gadget.physical_qubits = (2 * c.n) + c.gadget);
            let corrupt = { gadget with vertex_checks = List.tl gadget.vertex_checks } in
            require "missing vertex measurement is rejected"
              (try
                 Pinnacle_code.check_seed_gadget corrupt;
                 false
               with Invalid_argument _ -> true);
            Printf.printf
              "GB%d %s: %d base edges, %d augmentation edges, %d gauge checks, %d physical qubits with \
               parent, exact expansion/parity/rank passed\n\
               %!"
              c.n name (List.length gadget.base_edges) (List.length gadget.extra_edges)
              (List.length gadget.gauge_checks) gadget.physical_qubits)
          [ ("X_L", seeds.xl); ("Z_L", seeds.zl); ("X_R", seeds.xr); ("Z_R", seeds.zr) ];
        let left = Pinnacle_code.make_seed_gadget c block seeds.xl in
        let bridge = Pinnacle_code.make_bridge left left in
        Pinnacle_code.check_bridge bridge;
        Pinnacle_code.check_split_frame bridge.joined (Pinnacle_code.split_frame bridge.joined);
        require "published bridge footprint"
          (bridge.joined.physical_qubits - (2 * left.physical_qubits) = c.bridge);
        let corrupt =
          { bridge with joined = { bridge.joined with vertex_checks = List.tl bridge.joined.vertex_checks } }
        in
        require "altered bridge is rejected"
          (try
             Pinnacle_code.check_bridge corrupt;
             false
           with Invalid_argument _ -> true);
        (* This service fixture tests compiler mechanics; it is not paper hardware. *)
        let machine = Sysc_machine.of_text compiler_fixture_machine in
        let body, span = Pinnacle_code.schedule_extraction_round ~machine ~name:"pinnacleSeedRound" left in
        require "physical extraction is nonempty" (body <> Sys_ast.Skip);
        require "physical extraction has finite positive span"
          (match span with Gexpr.Lit n -> n > 0 | _ -> false);
        let rounds = c.distance + 2 in
        let physical = Pinnacle_code.seed_measurement ~name:"pinnacleSeedMeasurement" ~rounds left in
        require "C2 validates every actual merged-check circuit"
          (Pinnacle_code.check_seed_measurement ~rounds left physical
          = List.length (left.parent_checks @ left.vertex_checks @ left.gauge_checks));
        let corrupted =
          Sysc_ir.items physical.ubody
          |> List.map (function
               | Sysc_ir.Op (Sysc_ir.Parity (v, _, m, bs, d, bits)) ->
                   Sysc_ir.Op (Sysc_ir.Parity (v, Gexpr.Lit 1, m, bs, d, bits))
               | p -> p)
          |> Sysc_ir.seq_all
        in
        require "wrong returned logical parity is rejected"
          (try
             ignore (Pinnacle_code.check_seed_measurement ~rounds left { physical with ubody = corrupted });
             false
           with Invalid_argument _ -> true);
        let wrong_stride =
          Sysc_ir.map_idx_prog
            (fun e -> Gexpr.fold (Gexpr.subst_idx [ ("round", Gexpr.Lit 0) ] e))
            physical.ubody
        in
        require "overwriting earlier round syndromes is rejected"
          (try
             ignore (Pinnacle_code.check_seed_measurement ~rounds left { physical with ubody = wrong_stride });
             false
           with Invalid_argument _ -> true);
        let body, span =
          Pinnacle_code.schedule_seed_measurement ~machine ~name:"pinnacleSeedMeasurement"
            ~rounds:(c.distance + 2) left
        in
        require "complete physical measurement is nonempty" (body <> Sys_ast.Skip);
        require "complete physical measurement has finite positive span"
          (match span with Gexpr.Lit n -> n > 0 | _ -> false);
        Printf.printf
          "GB%d bridge: %d added physical qubits, complete split frame and existing physical scheduling passed\n\
           %!"
          c.n c.bridge)
      [ 10; 16; 24 ]
