open Formalrv_compile
open Gexpr

let machine_text = "machine { qubits: 32 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 1500 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }"
let specs = "spec flip:\n  resource { qubits: 7 total, runtime: 50 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\nspec program:\n  resource { qubits: 14 total, runtime: 50 ns }\n"
let source = "code steane d=3\ngadget flip(q):\n  frame X q[q]\nprogram[q: 2, c: 0]:\n  flip(0)\n  flip(1)\n"
let refuse f = match f () with
  | _ -> failwith "invalid system contract was accepted"
  | exception Machine_decl.Bad _ -> ()

let () =
  let contract name = "spec " ^ name ^ ":\n resource { qubits: 7 total, runtime: 50 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }" in
  let declarations=System_contracts.parse (contract "forward" ^ "\n" ^ contract "!rev!forward") in
  assert (List.map(fun d->d.System_contracts.name)declarations=["forward";"!rev!forward"]);
  List.iter(fun name->refuse(fun()->System_contracts.parse(contract name)))
    ["!rev!";"!rev!!rev!forward";"!bad!forward";"!rev!factory"]

let () =
  let clause = "  resource_interface { borrows: data[q:q+6]; private: none; returns: none; private_qubits: 0 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }" in
  let one = List.hd (System_contracts.of_text specs) in
  let authored = System_contracts.of_text (one ^ "\n" ^ clause) in
  assert (String.ends_with ~suffix:clause (List.hd authored));
  let fields = Machine_decl.required_of_text machine_text in
  let code = Code.of_name "steane" 3 in
  let target = (Rules1.compile code (Qppm_parse.parse_file source)).file in
  let contracts = authored @ List.tl (System_contracts.of_text specs) in
  let output = Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
      ~contracts code target in
  assert (List.mem (List.hd authored) output.sblock);
  refuse (fun () -> System_contracts.carry contracts one);
  refuse (fun () -> System_contracts.of_text (one ^ "\n" ^ clause ^ "\n" ^ clause));
  refuse (fun () -> System_contracts.of_text (one ^
    "\n  resource_interface { borrows: none; private: none }"))

let () =
  let fields = Machine_decl.required_of_text machine_text in
  let code = Code.of_name "steane" 3 in
  let input = Qppm_parse.parse_file source in
  let target = (Rules1.compile code input).file in
  let contracts = System_contracts.of_text specs in
  let output = Rules2.compile ~m:(Rules2.machine_of_kvs fields) ~mkvs:fields
      ~contracts code target in
  let rec starts = function
    | Sys_ast.Call (_, _, at) -> [at]
    | Seq (a,b) -> starts a @ starts b
    | Skip -> []
    | _ -> failwith "unexpected root body" in
  if starts output.body <> [Lit 0; Lit 0] then
    failwith ("calls not parallel: " ^ Sys_ast.render output);
  assert (List.for_all (fun spec -> List.mem spec output.sblock) contracts);
  assert (not (System_contracts.carry contracts (List.hd contracts)));
  refuse (fun () -> System_contracts.of_text "spec program:\n resource { qubits: 8, runtime: 50 ns }");
  refuse (fun () -> System_contracts.of_text "spec program:\n resource { qubits: 8 ns, runtime: 50 ns }");
  refuse (fun () -> System_contracts.of_text (specs ^ specs));
  refuse (fun () -> System_contracts.carry contracts
    "spec program:\n resource { qubits: 14 total, runtime: 49 ns }");
  refuse (fun () -> System_contracts.of_text
    "spec flip:\n resource { qubits: 7 total, runtime: 50 ns, gates: 0 total }");
  if Array.length Sys.argv = 2 then begin
    let base = Filename.concat Sys.argv.(1) "parallel_frames" in
    Artifact_io.write_file (base ^ ".qppm") source;
    Artifact_io.write_file (base ^ ".qec") (Qec_print.render target ^ "\n"
      ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n");
    Artifact_io.write_file (base ^ ".machine") (machine_text ^ "\n");
    Artifact_io.write_file (base ^ ".sysspec") specs;
    Artifact_io.write_file (base ^ ".sysprog") (Sys_ast.render output)
  end;
  print_endline "system contracts: input-driven parallel calls and malformed/conflicting contracts checked"
