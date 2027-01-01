(* The program's live-ancilla budget at the parameter point.

   A program whose data register reads a parameter (`LogicData: n`) has no witness when it is
   compiled at a point (`--point`), as every paper compile is.  Its live budget, the machine's
   qubits less the data register and its blocks' measure qubits, must be taken at that point, as
   the check before scheduling takes it (F50).  It was taken from the witness only, so such a
   program had no budget: its ancillas were never held to the machine's qubits, and the compiler
   emitted a schedule the VM refused (Cain-Xu at 0.95 times its qubits: the VM bounded the
   `hadamards` statement at 381,355 qubits on a machine of 380,950).

   Checked at n = 5 on a [[1,1,1]] code: a request of 4 ancillas is refused on 8 qubits (budget 3)
   and compiles on 9 (budget 4). *)
open Formalrv_compile
open Test_support

let check label ok = if not ok then failwith ("program point budget: " ^ label)

let qec =
  String.concat "\n"
    [
      "params  n";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "";
      "program[LogicData: n, c: 0, ancilla: 4] (Surface[n] LogicData, Surface[4] LogicalAncilla):";
      "  alloc ancilla[0,4)";
      "  prepare |+> -> ancilla[0,4)";
      "";
    ]

let machine qubits =
  String.concat ""
    [
      Printf.sprintf "machine { qubits: %d total, decoders: 12 total, factories: 28 total, " qubits;
      "classical_data_bandwidth: 192 bits/us, qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 64 \
       qubits/us, ";
      "max_parallel_gates: 96 total, gate1q_ns: 40 ns, gate2q_ns: 80 ns, measure_ns: 700 ns, reset_ns: 400 \
       ns, ";
      "route_latency_ns: 1500 ns, decoder_latency_ns: 12000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 40 ns }\n";
    ]

let compile qubits =
  Parameter_point.point := Some [ ("n", 5) ];
  let text = machine qubits in
  let m = Sysc_machine.of_text text in
  try
    ignore
      (Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "derive-contracts" ]
         ~machine_inputs:(Machine_text.machine_inputs text) ~machine:m ~spec_text:""
         (Qec_text_input.parse qec));
    None
  with Sysc_ir.Refused msg -> Some msg

let () =
  (match compile 8 with
  | Some msg -> check ("the refusal names the live budget: " ^ msg) (contains msg "live-qubit budget 3")
  | None -> check "4 ancillas beside a 5-qubit data register are refused on 8 qubits" false);
  (match compile 9 with
  | Some msg -> check ("the same program compiles on 9 qubits: " ^ msg) false
  | None -> ());
  print_endline "program_point_budget: ok"
