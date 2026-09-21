open Formalrv_compile

let machine duration = Printf.sprintf
  "machine { qubits: 32 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 1500 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: %d ns }" duration

let specs width duration = Printf.sprintf
  "spec flip:\n  resource { qubits: %d total, runtime: %d ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\nspec program:\n  resource { qubits: %d total, runtime: %d ns }\n"
  width duration (2 * width) duration

let negative = { Code.steane with name="NegativeLogicalSteane";
  log_x=List.map (fun (row : Code.oper) -> {row with negative=true}) Code.steane.log_x }

let () =
  if Array.length Sys.argv <> 2 then failwith "direct_frames <output-directory>";
  List.iter (fun (name, code, axis, duration) ->
    let text = Printf.sprintf "gadget flip(q):\n  frame %s q[q]\nprogram[q: 2, c: 0]:\n  flip(0)\n  flip(1)\n" axis in
    let input = { (Qppm_parse.parse_file text) with codes_decl=[code];
      code_decl=Some(code.Code.name,code.d) } in
    let target = (Rules1.compile code input).file in
    let fields = Machine_decl.required_of_text (machine duration) in
    let contracts = System_contracts.of_text (specs code.n duration) in
    let output = Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields ~contracts code target in
    let base = Filename.concat Sys.argv.(1) name in
    Artifact_io.write_file (base ^ ".qec") (Qec_print.render target);
    Artifact_io.write_file (base ^ ".sysprog") (Sys_ast.render output);
    Artifact_io.write_file (base ^ ".machine") (machine duration ^ "\n");
    Artifact_io.write_file (base ^ ".sysspec") (specs code.n duration);
    Printf.printf "%s: hand upper %d ns, physical data %d qubits\n" name duration (2*code.n))
    ["steane_x",Code.steane,"X",50; "steane_y",Code.steane,"Y",125;
     "five_y",Code.five_qubit,"Y",80; "negative_x",negative,"X",75]
