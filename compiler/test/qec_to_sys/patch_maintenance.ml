(* `reserve-maintenance` and a maintained patch beside a factory request.

   The VM charges a `patch` block its maintenance load from its request to its release, and a
   factory request its contract's services.  The program: a fresh logical ancilla filled by a
   factory, a |Y+> state (a system request, as a |T> state is).  On a machine of 2 parallel gates
   the patch's maintenance takes both and the factory one more: the VM refuses the listing
   (`max_parallel_gates: reservation 3 exceeds limit 2`).  With the option the compiler's C6
   charges the patch from its request to its release too, and refuses at the same point; a
   factory that holds no gates is admitted. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL patch maintenance: %s\n" label;
    exit 1)

let qec state =
  String.concat "\n"
    [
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
      "";
      "program[LogicData: 0, c: 0, ancilla: 9] (Surface[0] LogicData, Surface[1] LogicalAncilla):";
      "  alloc LogicalAncilla[0,1)";
      state;
      "";
    ]

let machine gates =
  String.concat ""
    [
      "machine { qubits: 100 total, factories: 1 total, max_parallel_gates: 2 total, decoders: 1 total, ";
      "classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 100 \
       qubits/us, ";
      "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 \
       ns, ";
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n\n";
      "spec factory:\n";
      Printf.sprintf
        "  resource { output_qubits: 9 total, workspace_qubits: 4 total, latency: 5000 ns, gates: %d total, "
        gates;
      "decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us }\n";
    ]

let round =
  "  resource { qubits: 17 total, runtime: 100000 ns, gates: 2 total, factories: 0 total, decoders: 1 total, \
   classical_data_bandwidth: 8 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 100 \
   qubits/us }\n"

let spec_text =
  String.concat ""
    [
      "spec surfaceRound:\n";
      round;
      "spec surfaceRoundLogicalAncilla:\n";
      round;
      "spec program:\n\
      \  resource { qubits_min: 9 total, qubits: 100 total, runtime_min: 1 ns, runtime: 1000000 ns }\n";
    ]

let compile opts gates state =
  match
    Sysc.compile ~maintain:true ~keep_ir:false ~opts
      ~machine:(Sysc_machine.of_text (machine gates))
      ~spec_text
      (Qec_text_input.parse (qec state))
  with
  | out -> Ok (Sys_render.render out.Compile_output.file)
  | exception Sysc_ir.Refused m -> Error m

let contains (sub : string) (s : string) : bool =
  let n = String.length sub and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  List.iter
    (fun (name, state) ->
      (match compile [ "reserve-maintenance" ] 1 state with
      | Error m ->
          check
            (name ^ ": refused at C6 with the patch's maintenance (" ^ m ^ ")")
            (contains "C6: max_parallel_gates load 3 at t=1000 exceeds the machine's 2" m)
      | Ok _ -> check (name ^ ": a factory request beside a maintained patch over the gates is refused") false);
      (match compile [ "reserve-maintenance" ] 0 state with
      | Ok listing ->
          check
            (name ^ ": a factory that holds no gates is admitted, the request on the patch")
            (contains "request_magic" listing && contains "patch  ancilla[0:8]" listing)
      | Error m -> check (name ^ ": a factory that holds no gates is admitted: " ^ m) false);
      match compile [] 1 state with
      | Ok _ -> ()
      | Error m ->
          check
            (name ^ ": without the option the compiler does not charge background maintenance: " ^ m)
            false)
    [ ("|Y+>", "  prepare |Y+> -> LogicalAncilla[0,1)"); ("|T>", "  1 magic |T> -> LogicalAncilla[0,1)") ];
  print_endline
    "patch maintenance: with `reserve-maintenance` C6 charges a maintained patch from its request to its \
     release, so a factory request beside it over the machine's gates is refused as the VM refuses it, for \
     |Y+> and |T> alike"
