open Formalrv_compile

let require name condition = if not condition then failwith name
let () =
  let blocks = Pinnacle_code.all () in
  let catalog = Pinnacle_code.checked_catalog blocks in
  require "declarations only, with no program comments" (not (String.contains catalog '#'));
  require "all five paper dimensions"
    (List.map (fun (c : Code.block) -> c.n,c.k,c.d) blocks =
      [30,8,4;62,10,6;126,12,10;254,14,16;510,16,24]);
  List.iter2 (fun (seed : Pinnacle.code) (block : Code.block) ->
    require "all redundant paper check rows retained" (List.length block.stabs=seed.n);
    require "every paper stabilizer has weight six"
      (List.for_all (fun op -> List.length (Code.support op)=6) block.stabs);
    (* These supports are transcribed separately from Eqs. (gb-sx, gb-sz),
       fixing the L/R sector and inverse-shift convention. *)
    let x0=List.hd block.stabs and z0=List.nth block.stabs seed.lift in
    let expected_x=List.sort compare (seed.a @ List.map ((+) seed.lift) seed.b) in
    let expected_z=List.sort compare
      (List.map (fun b -> (seed.lift-b) mod seed.lift) seed.b @
       List.map (fun a -> seed.lift+(seed.lift-a) mod seed.lift) seed.a) in
    require "paper X0" (Code.support x0=expected_x);
    require "paper Z0 inverse convention" (Code.support z0=expected_z);
    require "check rank fixes complete dimension"
      (Code.symplectic_rank block.n block.stabs=block.n-block.k);
    (* The existing admission checker must detect a deliberately broken
       complete basis, not just accept our generated one. *)
    let bad={block with log_z=List.tl block.log_z @ [List.hd block.log_z]} in
    require "permuted dual basis is rejected" (not (Code.check_wf bad).wf_ok);
    let bad_dimension={block with k=block.k+1} in
    require "incorrect dimension is rejected" (not (Code.check_wf bad_dimension).wf_ok))
    Pinnacle.codes blocks;
  List.iter2 (fun (c : Pinnacle.code) (block : Code.block) ->
    match Pinnacle_code.sparse_seeds c with
    | None -> require "only d4 lacks a published seed set" (c.distance=4)
    | Some seeds ->
        let half=c.k/2 in
        let expected_weight=if c.distance=24 then 26 else c.distance in
        let seed_rows=[true,false,seeds.xl;false,false,seeds.zl;
                       true,true,seeds.xr;false,true,seeds.zr] in
        List.iter (fun (x_axis,right,seed) ->
          require "published seed weight" (List.length (Code.support seed)=expected_weight);
          require "published seed is a normalizer row"
            (List.for_all (Code.commutes seed) block.stabs);
          let shift=(if x_axis then 0 else c.k)+(if right then half else 0) in
          let coordinates=List.map (fun (_,op) -> Pinnacle_code.logical_coordinates block op)
            (Pinnacle_code.orbit c seed) |> List.sort_uniq compare in
          require "every nonidentity sector Pauli has exactly one cyclic representative"
            (coordinates=List.init c.lift (fun mask -> (mask+1) lsl shift));
          require "identity requires no gadget"
            (Pinnacle_code.sector_representative c block ~x_axis ~right ~mask:0=None);
          List.iter (fun mask ->
            match Pinnacle_code.sector_representative c block ~x_axis ~right ~mask with
            | None -> failwith "nonzero sector mask produced no measurement"
            | Some (amount,op) ->
                require "selected representative preserves full physical support"
                  (op=Pinnacle_code.cyclic_shift c amount seed);
                require "selected representative has requested logical class"
                  (Pinnacle_code.logical_coordinates block op=mask lsl shift))
            [1;(1 lsl (half-1));c.lift]) seed_rows;
        List.iteri (fun j check ->
          let next=(j/c.lift)*c.lift+(j+1) mod c.lift in
          require "cyclic physical shift is a check automorphism"
            (Pinnacle_code.cyclic_shift c 1 check=List.nth block.stabs next)) block.stabs;
        let broken={seeds.xl with sites=List.tl seeds.xl.sites} in
        require "one-site seed corruption is detected"
          (not (List.for_all (Code.commutes broken) block.stabs))) Pinnacle.codes blocks;
  Printf.printf "Pinnacle codes: five stabilizer families, four published sparse seed sets, complete sector orbits, paired bases, parser roundtrip and negative controls passed\n%!";
  if Array.exists ((=) "--gadgets") Sys.argv then
    List.iter (fun distance ->
      let c=Pinnacle.code distance in
      let block=List.find (fun (b : Code.block) -> b.d=distance) blocks in
      let seeds=Option.get(Pinnacle_code.sparse_seeds c) in
      List.iter (fun (name,seed) ->
        let gadget=Pinnacle_code.make_seed_gadget c block seed in
        Pinnacle_code.check_seed_gadget gadget;
        let frame=Pinnacle_code.split_frame gadget in
        Pinnacle_code.check_split_frame gadget frame;
        let changed=ref false in
        let masks=List.map(fun mask -> match mask with
          | _::rest when not !changed -> changed:=true;rest | _ -> mask) frame.readout_masks in
        require "a split frame has nontrivial signs" !changed;
        require "wrong split correction sign is rejected"
          (try Pinnacle_code.check_split_frame gadget {frame with readout_masks=masks};false
           with Invalid_argument _ -> true);
        require "paper seed gadget physical footprint"
          (gadget.physical_qubits=2*c.n+c.gadget);
        let corrupt={gadget with vertex_checks=List.tl gadget.vertex_checks} in
        require "missing vertex measurement is rejected"
          (try Pinnacle_code.check_seed_gadget corrupt;false with Invalid_argument _ -> true);
        Printf.printf "GB%d %s: %d base edges, %d augmentation edges, %d gauge checks, %d physical qubits with parent, exact expansion/parity/rank passed\n%!"
          c.n name (List.length gadget.base_edges) (List.length gadget.extra_edges)
          (List.length gadget.gauge_checks) gadget.physical_qubits)
        ["X_L",seeds.xl;"Z_L",seeds.zl;"X_R",seeds.xr;"Z_R",seeds.zr];
      let left=Pinnacle_code.make_seed_gadget c block seeds.xl in
      let bridge=Pinnacle_code.make_bridge left left in
      Pinnacle_code.check_bridge bridge;
      Pinnacle_code.check_split_frame bridge.joined (Pinnacle_code.split_frame bridge.joined);
      require "published bridge footprint"
        (bridge.joined.physical_qubits-2*left.physical_qubits=c.bridge);
      let corrupt={bridge with joined={bridge.joined with
          vertex_checks=List.tl bridge.joined.vertex_checks}} in
      require "altered bridge is rejected"
        (try Pinnacle_code.check_bridge corrupt;false with Invalid_argument _->true);
      (* This service fixture tests compiler mechanics; it is not paper hardware. *)
      let machine=Sysc_machine.of_text
        "machine { qubits: 10000 total, factories: 1 total, max_parallel_gates: 64 total, decoders: 4 total, classical_data_bandwidth: 8192 bits/us, qubit_routing_bandwidth: 1024 qubits/us, ancilla_bandwidth: 1024 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }" in
      let body,span=Pinnacle_code.schedule_extraction_round ~machine ~name:"pinnacleSeedRound" left in
      require "physical extraction is nonempty" (body<>Sys_ast.Skip);
      require "physical extraction has finite positive span"
        (match span with Gexpr.Lit n->n>0 | _->false);
      let rounds=c.distance+2 in
      let physical=Pinnacle_code.seed_measurement ~name:"pinnacleSeedMeasurement" ~rounds left in
      require "C2 validates every actual merged-check circuit"
        (Pinnacle_code.check_seed_measurement ~rounds left physical=
          List.length(left.parent_checks@left.vertex_checks@left.gauge_checks));
      let corrupted=Sysc_ir.items physical.ubody |> List.map(function
        | Sysc_ir.Op(Sysc_ir.Parity(v,_,m,bs,d,bits))->
            Sysc_ir.Op(Sysc_ir.Parity(v,Gexpr.Lit 1,m,bs,d,bits)) | p->p) |> Sysc_ir.seq_all in
      require "wrong returned logical parity is rejected"
        (try ignore(Pinnacle_code.check_seed_measurement ~rounds left {physical with ubody=corrupted});false
         with Invalid_argument _->true);
      let wrong_stride=Sysc_ir.map_idx_prog (fun e->Gexpr.fold(Gexpr.subst_idx["round",Gexpr.Lit 0]e)) physical.ubody in
      require "overwriting earlier round syndromes is rejected"
        (try ignore(Pinnacle_code.check_seed_measurement ~rounds left {physical with ubody=wrong_stride});false
         with Invalid_argument _->true);
      let body,span=Pinnacle_code.schedule_seed_measurement ~machine ~name:"pinnacleSeedMeasurement"
          ~rounds:(c.distance+2) left in
      require "complete physical measurement is nonempty" (body<>Sys_ast.Skip);
      require "complete physical measurement has finite positive span"
        (match span with Gexpr.Lit n->n>0 | _->false);
      Printf.printf "GB%d bridge: %d added physical qubits, complete split frame and existing physical scheduling passed\n%!"
        c.n c.bridge) [10;16;24]
