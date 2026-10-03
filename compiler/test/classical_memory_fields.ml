open Formalrv_compile

let block_fields =
  "qubits: 9739 total, decoders: 5 total, factories: 1 total, " ^
  "classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 16 qubits/us, " ^
  "ancilla_bandwidth: 64 qubits/us, max_parallel_gates: 1 total, " ^
  "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, " ^
  "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, " ^
  "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns"

let plain = "machine { " ^ block_fields ^ " }"
let memory = ", classical_memory: 8000000 bits"
let window = ", decoder_window_rounds: 27 total"

let refused label fragment action =
  match action () with
  | _ -> failwith ("accepted " ^ label)
  | exception Machine_decl.Bad message ->
      let n = String.length fragment in
      let rec find i = i + n <= String.length message &&
        (String.sub message i n = fragment || find (i + 1)) in
      if not (find 0) then failwith (label ^ ": refused with `" ^ message ^ "`")

let last = function [] -> failwith "empty block" | lines -> List.nth lines (List.length lines - 1)

let () =
  (* Undeclared: both printers reproduce the declaration, with nothing added. *)
  let fields = Machine_decl.required_of_text plain in
  if List.mem_assoc "classical_memory" fields || List.mem_assoc "decoder_window_rounds" fields then
    failwith "an undeclared field was invented";
  if last (Rules2.machine_block fields) <> plain then failwith "R2 block changed without the fields";
  let staged = Sysc_machine.of_text plain in
  if Sysc.machine_block staged <> [ plain ] then failwith "staged block changed without the fields";
  if staged.Sysc_machine.classical_memory <> None || staged.Sysc_machine.decoder_window_rounds <> None then
    failwith "staged machine invented a field";
  (* Declared, in either order in the source: printed last, memory before window. *)
  List.iter (fun (suffix, expected) ->
    let text = "machine { " ^ block_fields ^ suffix ^ " }" in
    let fields = Machine_decl.required_of_text text in
    let printed = "machine { " ^ block_fields ^ expected ^ " }" in
    if last (Rules2.machine_block fields) <> printed then failwith ("R2 block: " ^ suffix);
    if Sysc.machine_block (Sysc_machine.of_text text) <> [ printed ] then failwith ("staged block: " ^ suffix);
    ignore (Rules2.machine_of_kvs fields);
    if List.sort compare (Machine_decl.parse_line printed) <> List.sort compare fields then
      failwith ("roundtrip: " ^ suffix))
    [ memory, memory; window, window; memory ^ window, memory ^ window; window ^ memory, memory ^ window ];
  let staged = Sysc_machine.of_text ("machine { " ^ block_fields ^ window ^ memory ^ " }") in
  if staged.Sysc_machine.classical_memory <> Some 8000000 ||
     staged.Sysc_machine.decoder_window_rounds <> Some 27 then failwith "staged machine fields";
  (* A zero memory capacity is accepted (it refuses everything, so it is conservative);
     a zero decoder window is refused in every spelling. *)
  let multiline = "machine {\n  " ^ block_fields ^ ",\n  classical_memory: 0 bits,\n  decoder_window_rounds: 1 total\n}" in
  let zero = Machine_decl.required_of_text multiline in
  if List.assoc "classical_memory" zero <> 0 || List.assoc "decoder_window_rounds" zero <> 1 then
    failwith "multiline declaration";
  let window_positive = "machine: `decoder_window_rounds` must be positive" in
  refused "zero window, multiline" window_positive (fun () ->
    Machine_decl.required_of_text
      ("machine {\n  " ^ block_fields ^ ",\n  decoder_window_rounds: 0 total\n}"));
  refused "zero window, block" window_positive (fun () ->
    Machine_decl.parse_block "machine { decoder_window_rounds: 0 total }");
  refused "zero window, key=value" window_positive (fun () ->
    Machine_decl.parse_line "machine decoder_window_rounds=0 total");
  refused "zero window, staged" window_positive (fun () ->
    Sysc_machine.of_text ("machine { " ^ block_fields ^ ", decoder_window_rounds: 0 total }"));
  let legacy = Machine_decl.parse_line "machine classical_memory=64 bits decoder_window_rounds=3 total" in
  if legacy <> [ "classical_memory", 64; "decoder_window_rounds", 3 ] then failwith "key=value spelling";
  (* Units and duplicates are refused as for every other field. *)
  List.iter (fun (text, fragment) -> refused text fragment (fun () -> Machine_decl.parse_block text))
    [ "machine { classical_memory: 8 }", "machine: missing unit";
      "machine { classical_memory: 8 total }", "machine: wrong dimension";
      "machine { classical_memory: 8 bits/us }", "machine: wrong dimension";
      "machine { classical_memory: 8 bytes }", "machine: unknown unit";
      "machine { classical_memory: -8 bits }", "machine: expected a nonnegative";
      "machine { classical_memory: 1.5 bits }", "machine: expected a nonnegative";
      "machine { decoder_window_rounds: 3 }", "machine: missing unit";
      "machine { decoder_window_rounds: 3 bits }", "machine: wrong dimension";
      "machine { decoder_window_rounds: 3 ns }", "machine: wrong dimension";
      "machine { qubits: 9 bits }", "machine: wrong dimension";
      "machine { classical_data_bandwidth: 9 bits }", "machine: wrong dimension";
      "machine { classical_memory: 8 bits, classical_memory: 8 bits }", "`machine`: field";
      "machine { decoder_window_rounds: 3 total, decoder_window_rounds: 4 total }", "`machine`: field";
      "machine { classical_memory_bits: 8 bits }", "machine: unknown field" ];
  refused "key=value wrong unit" "machine: wrong dimension" (fun () ->
    Machine_decl.parse_line "machine classical_memory=64 total");
  (* An authored contract may promise an upper bound on its own classical memory. *)
  let services = "gates: 1 total, factories: 0 total, decoders: 1 total, " ^
    "classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 2 qubits/us" in
  let contract extra = "spec probe:\n  resource { qubits: 5 total, runtime: 18800 ns, " ^ services ^ extra ^ " }" in
  (match System_contracts.parse (contract "") with
   | [ d ] ->
       if d.System_contracts.text <> contract "" then failwith "contract text changed without the field";
       if List.mem_assoc "classical_memory" d.System_contracts.fields then failwith "contract field invented"
   | _ -> failwith "contract parse");
  (match System_contracts.parse (contract ", classical_memory: 4096 bits") with
   | [ d ] ->
       if d.System_contracts.text <> contract ", classical_memory: 4096 bits" then failwith "contract text";
       if List.assoc_opt "classical_memory" d.System_contracts.fields <> Some 4096 then failwith "contract field"
   | _ -> failwith "contract parse");
  (match System_contracts.parse
     ("spec program:\n  resource { qubits: 9 total, runtime: 100 ns, classical_memory: 64 bits }") with
   | [ d ] ->
       if List.assoc_opt "classical_memory" d.System_contracts.fields <> Some 64 then failwith "program field"
   | _ -> failwith "program parse");
  (match System_contracts.parse (contract ", classical_memory: 2 * n + 1 bits") with
   | [ d ] ->
       if List.mem_assoc "classical_memory" d.System_contracts.fields then failwith "symbolic bound folded";
       if System_contracts.evaluate [ "n", 5 ] d |> List.assoc "classical_memory" <> 11 then
         failwith "symbolic bound"
   | _ -> failwith "contract parse");
  List.iter (fun (extra, fragment) -> refused extra fragment (fun () -> System_contracts.parse (contract extra)))
    [ ", classical_memory: 4096 total", "wrong dimension";
      ", classical_memory: 4096 bits/us", "wrong dimension";
      ", classical_memory: 4096", "expected resource expression and explicit unit";
      ", classical_memory: 1 bits, classical_memory: 2 bits", "declared twice";
      ", buffer_bits: 4096 bits", "unknown resource" ];
  (* A factory contract too; without the field its declaration is unchanged. *)
  let factory extra = "spec factory:\n  resource { output_qubits: 9 total, " ^
    "workspace_qubits: 17 total, latency: 135000 ns, gates: 1 total, decoders: 1 total, " ^
    "classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 2 qubits/us" ^ extra ^ " }" in
  (match Factory_decl.of_text (factory "") with
   | Some f ->
       if Factory_decl.declaration f <> factory "" then failwith "factory changed without the field";
       if List.mem_assoc "classical_memory" (Factory_decl.fields f) then failwith "factory field invented"
   | None -> failwith "factory parse");
  (match Factory_decl.of_text (factory ", classical_memory: 512 bits") with
   | Some f ->
       if Factory_decl.declaration f <> factory ", classical_memory: 512 bits" then failwith "factory text";
       if List.assoc_opt "classical_memory" (Factory_decl.fields f) <> Some 512 then failwith "factory field";
       if Factory_decl.workspace_qubits f <> 17 then failwith "factory workspace"
   | None -> failwith "factory parse");
  List.iter (fun (extra, fragment) -> refused extra fragment (fun () -> Factory_decl.of_text (factory extra)))
    [ ", classical_memory: 512 total", "wrong dimension";
      ", classical_memory: 512", "missing unit";
      ", classical_memory: 1 bits, classical_memory: 2 bits", "declared twice" ];
  print_endline "classical memory fields: optional machine, contract and factory fields parsed, carried and printed last; undeclared output unchanged; wrong units and duplicates refused"
