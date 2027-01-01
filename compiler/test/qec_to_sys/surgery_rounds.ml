(* The surgery round count (Code.rounds): d, or ceil(2d/3) for the codes FORMALRV_SURGERY_TWO_THIRDS names
   (Cain-Xu's surgery cycle tau_s ~ 2d/3). One setting must hold for the whole run: R1's merges and their records,
   the admission's family count (Qec_families.rounds) and the staged compiler read the same number. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL surgery rounds: %s\n" label;
    exit 1)

let () =
  Unix.putenv "FORMALRV_SURGERY_TWO_THIRDS" "surface";
  let surface = Code.of_name "surface" 3 and other = Code.of_name "steane" 3 in
  check "a named code runs ceil(2d/3) rounds" (Code.rounds surface = 2);
  check "another code keeps d" (Code.rounds other = 3);
  let source =
    Qppm_parse.parse_file
      "code surface d=3\n\
       program[q: 4, c: 4]:\n\
      \  measure Z q[0] Z q[1] -> c[0]\n\
      \  measure X q[1] X q[2] -> c[1]\n"
  in
  let file = (Rules1.compile surface source).Rules1.file in
  let text = Qec_print.render file in
  let count sub =
    let n = String.length sub in
    let rec go i acc =
      if i + n > String.length text then acc
      else go (i + 1) (if String.sub text i n = sub then acc + 1 else acc)
    in
    go 0 0
  in
  check "every extraction and decode of a merge runs 2 rounds" (count "rounds=2" > 0 && count "rounds=3" = 0);
  let machine =
    String.concat ""
      [
        "machine { qubits: 1000000000 total, factories: 4 total, max_parallel_gates: 1000000000 total, \
         decoders: 1000000000 total, ";
        "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
         ancilla_bandwidth: 1000000000 qubits/us, ";
        "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 \
         ns, decoder_latency_ns: 10000 ns, ";
        "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
      ]
  in
  let spec_text =
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: 100000000000000 \
     ns }\n"
  in
  (match
     Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine) ~spec_text
       (Qec_text_input.parse text)
   with
  | _ -> ()
  | exception e -> check ("the staged compiler accepts the 2-round merges: " ^ Printexc.to_string e) false);
  print_endline
    "surgery rounds: ceil(2d/3) for the named code in R1's merges, the admission and the staged compiler"
