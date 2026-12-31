(* `derive-contracts` on two corpus programs with its equivalence switches on.

   The contract derivation shares work on the strength of what its walk reads of a statement
   (Qubit_scopes.unread: instances that differ only in addresses, trips that differ only in
   addresses) and of what a sum reads of its environment (Sysc_box.inputs).  SYSC_QUBITS_CHECK=1
   and SYSC_BOX_CHECK=1 redo every shared walk, trip and sum and stop on a difference, so a change
   of the walk that the rule does not follow fails here and not in a paper compile.  Checked:
   - each program compiles to the same listing and report with the switches on;
   - the switches have something to check: in the finished listing of each program a walk is
     shared by instances or a loop has trips alike (asked of Sysc_qubits on the listing itself).

   The programs are FormalRV/Examples/QParamPPM/ZZmerge (a merge and its extraction: round helpers
   at several addresses) and FormalRV/Examples/AncillaPreparation/bandwidth5 (batched requests:
   loops at a stride), each at its witness. *)
open Formalrv_compile
module Q = Sysc_qubits

let check label ok = if not ok then failwith ("derive checks: " ^ label)

let zzmerge =
  String.concat "\n"
    [
      "params  a, b";
      "witness a=0, b=1";
      "";
      "codes:";
      "  Surface [[9,1,3]]:";
      "    stab    X[1]X[2]";
      "    stab    X[0]X[1]X[3]X[4]";
      "    stab    X[4]X[5]X[7]X[8]";
      "    stab    X[6]X[7]";
      "    stab    Z[0]Z[3]";
      "    stab    Z[1]Z[2]Z[4]Z[5]";
      "    stab    Z[3]Z[4]Z[6]Z[7]";
      "    stab    Z[5]Z[8]";
      "    logX[0] X[0]X[3]X[6]";
      "    logZ[0] Z[0]Z[1]Z[2]";
      "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
       blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
       ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
       check_prepare=|+> check_read=X split=Z";
      "";
      "program[LogicData: 2, c: 48, ancilla: 55] (Surface[2] LogicData, Surface[0] LogicalAncilla):";
      "  alloc ancilla[0,1)";
      "  prepare |+> -> ancilla[0,1)";
      "  alloc ancilla[1,7)";
      "  merged2 LogicDataMerged0 = merge Z[LogicData[a][0]] Z[LogicData[b][0]] with ancilla[0,1) checks \
       ancilla[1,7) -> c[0,6) commuting=proved";
      "  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,24*(1 - (1 - (a - b + (b - a)))) + 31) -> \
       syndrome[0,24*(1 - (1 - (a - b + (b - a)))) + 24)";
      "  decode rounds=3 syndrome[0,24*(1 - (1 - (a - b + (b - a)))) + 24)";
      "  decode rounds=3 c[0,6)";
      "  Z[LogicData[a][0]] Z[LogicData[b][0]] = split LogicDataMerged0";
      "  frame on c[4,6) X[LogicData[b][0]]";
      "";
    ]

let zzmerge_machine =
  String.concat ""
    [
      "machine { qubits: 9739 total, decoders: 5 total, factories: 1 total, classical_data_bandwidth: 128 \
       bits/us, ";
      "qubit_routing_bandwidth: 16 qubits/us, ancilla_bandwidth: 64 qubits/us, max_parallel_gates: 1 total, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 ns, ";
      "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
      "spec factory:\n";
      "  resource { output_qubits: 9 total, workspace_qubits: 819 total, latency: 135000 ns, gates: 1 total, ";
      "decoders: 1 total, classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 qubits/us }\n";
    ]

let bandwidth5 =
  String.concat "\n"
    [
      "params  n";
      "witness n=17";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "";
      "program[LogicData: 0, c: 0, ancilla: n] (Surface[0] LogicData, Surface[n] LogicalAncilla):";
      "  alloc ancilla[0,n)";
      "  prepare |+> -> ancilla[0,n)";
      "";
    ]

let bandwidth5_machine =
  String.concat ""
    [
      "machine { qubits: 1000 total, decoders: 12 total, factories: 28 total, classical_data_bandwidth: 192 \
       bits/us, ";
      "qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 5 qubits/us, max_parallel_gates: 96 total, ";
      "gate1q_ns: 40 ns, gate2q_ns: 80 ns, measure_ns: 700 ns, reset_ns: 400 ns, route_latency_ns: 1500 ns, ";
      "decoder_latency_ns: 12000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 40 ns }\n";
    ]

let compile qec machine_text point =
  Parameter_point.point := Some point;
  let machine = Sysc_machine.of_text machine_text in
  check "the machine text is the canonical one"
    (machine_text = Machine_text.canonical_machine ~inputs:(Machine_text.machine_inputs machine_text) machine);
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "derive-contracts" ]
      ~machine_inputs:(Machine_text.machine_inputs machine_text)
      ~machine ~spec_text:"" (Qec_text_input.parse qec)
  in
  (out, Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file, out.Compile_output.report)

let switches v =
  Unix.putenv "SYSC_QUBITS_CHECK" v;
  Unix.putenv "SYSC_BOX_CHECK" v

(* in the finished listing: the instances that share another's walk, the loops whose trips are alike *)
let shared (out : Compile_output.output) machine_text point : int * int =
  let f = out.Compile_output.file in
  let c =
    Qubit_scopes.make
      ~params:(List.map (fun (k, v) -> (k, Sysc_box.point v)) point)
      ~patch:None
      ~hold:(Gadget_qubits.op_hold (Sysc_machine.of_text machine_text))
      f.Sys_ast.gadgets
  in
  ignore
    (Q.derive c ~roots:[]
       ~footprint:(fun _ -> None)
       ~fixed:(fun _ -> None)
       ~data_register:None f.Sys_ast.gadgets f.Sys_ast.body);
  let instances =
    Hashtbl.fold
      (fun (name, box) _ n ->
        match Hashtbl.find_opt c.Qubit_scopes.gadgets name with
        | Some g when Qubit_scopes.shared_key c g box <> None -> n + 1
        | _ -> n)
      c.Qubit_scopes.memo 0
  in
  ( instances - Hashtbl.length c.Qubit_scopes.shared,
    Qubit_scopes.Loop.fold (fun _ alike n -> if alike then n + 1 else n) c.Qubit_scopes.alike 0 )

let () =
  let total =
    List.fold_left
      (fun (walks, loops) (name, qec, machine_text, point) ->
        switches "0";
        let out, listing, report = compile qec machine_text point in
        switches "1";
        let _, listing', report' = compile qec machine_text point in
        switches "0";
        check (name ^ ": the same listing with the switches on") (listing = listing');
        check (name ^ ": the same report with the switches on") (report = report');
        let w, l = shared out machine_text point in
        (walks + w, loops + l))
      (0, 0)
      [
        ("ZZmerge", zzmerge, zzmerge_machine, [ ("a", 0); ("b", 1) ]);
        ("bandwidth5", bandwidth5, bandwidth5_machine, [ ("n", 17) ]);
      ]
  in
  check "an instance shares another's walk in these listings" (fst total > 0);
  check "a loop has trips alike in these listings" (snd total > 0);
  Printf.printf
    "ok   derive checks: two corpus programs, the same listing and report with the switches on (%d instances \
     share a walk, %d loops have trips alike)\n"
    (fst total) (snd total)
