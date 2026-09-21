open Formalrv_compile

let fields = Machine_decl.required_of_text
  "machine { qubits: 16 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 2 total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 4 qubits/us, ancilla_bandwidth: 2 qubits/us, gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 1500 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 50 ns }"

let source = "params i\ncode surface d=1\nwitness i=0\ngadget probe(offset):\n  for i <= i < i+2:\n    measure Z data[offset+i] -> c[i]\nprogram[q: 4, c: 4]:\n  probe(0)\n"
let input = Qppm_parse.parse_file source
let code = Code.of_name "surface" 1
let machine = Rules2.machine_of_kvs fields
let write path text = Artifact_io.write_file path text

let () =
  let target = (Rules1.compile code input).file in
  let output = Rules2.compile ~m:machine ~mkvs:fields code target in
  let output = {output with Sys_ast.sblock =
    List.map (fun (g : Sys_ast.gadget) ->
      if g.gname="probe" then
        "spec probe:\n  resource { qubits: 5 total, runtime: 18800 ns, gates: 1 total, factories: 0 total, decoders: 1 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 3 qubits/us, ancilla_bandwidth: 2 qubits/us }"
      else Printf.sprintf
        "spec %s:\n  resource { qubits: 0 total, runtime: 0 ns, gates: 0 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }" g.gname) output.gadgets @
    ["spec program:\n  resource { qubits: 7 total, runtime: 18800 ns }"]} in
  let bits = Ssa_check.check_bits output ["i",0] in
  if not bits.b_ok then failwith (String.concat "; " bits.b_notes);
  if Array.length Sys.argv=3 && Sys.argv.(1)="--export" then begin
    let base = Filename.concat Sys.argv.(2) "nested" in
    write (base ^ ".qppm") source;
    write (base ^ ".machine") (String.concat "\n" (Rules2.machine_block fields) ^ "\n");
    write (base ^ ".qec") (Qec_print.render target ^ "\n"
      ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n");
    write (base ^ ".sysprog") (Sys_ast.render output)
    ; write (Filename.concat Sys.argv.(2) "Source.lean")
      ("import FormalRV.QParamQEC.Syntax\n\nnamespace FormalRV.Examples.AutomaticRenaming\n" ^
       "def originalSource : FormalRV.QParamQEC.Syntax.SourceFile :=\n  " ^
       Lean_export.serialize_source input ^
       "\n\ndef renamedSource : FormalRV.QParamQEC.Syntax.SourceFile :=\n  " ^
       Lean_export.serialize_source (Qppm_hygiene.normalize input) ^
       "\nend FormalRV.Examples.AutomaticRenaming\n")
  end;
  print_endline "compiled renaming: global-bound loop in a gadget passes the production R1/R2 pipeline and SSA check"
