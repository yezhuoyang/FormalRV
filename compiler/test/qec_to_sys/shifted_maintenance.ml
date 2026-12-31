(* Explicit maintenance in a gadget that its call shifts: the idle blocks are those of the whole register,
   whatever the gadget's base.  One program is written twice, with `@ shift(2*i)` and with the place as an
   argument; every block of the register gets the same rounds in both. *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then failwith ("shifted maintenance: " ^ label)

let machine =
  Sysc_machine.of_text
    (String.concat ""
       [
         "machine { qubits: 4000 total, factories: 1 total, max_parallel_gates: 64 total, decoders: 64 \
          total, ";
         "classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ancilla_bandwidth: \
          64 qubits/us, ";
         "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 \
          ns, ";
         "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
       ])

let spec_text =
  String.concat ""
    [
      "spec pair:\n\
      \  resource { qubits: 1000 total, runtime: 10000000 ns, gates: 8 total, factories: 0 total, decoders: \
       8 total, ";
      "classical_data_bandwidth: 256 bits/us, qubit_routing_bandwidth: 16 qubits/us, ancilla_bandwidth: 64 \
       qubits/us }\n\n";
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 4000 total, runtime_min: 1 ns, runtime: 100000000000 ns }\n";
    ]

let program ~formal ~wire ~call =
  Printf.sprintf
    "params n\n\
     witness n=3\n\
     code steane\n\
     gadget pair(%s):\n\
    \  measure Z data[%s] X data[%s] -> c[0]\n\
     program[q: 2*n + 1, c: 1]:\n\
    \  for 0 <= i < n:\n\
    \    %s\n"
    formal (wire 0) (wire 1) call

let compile text =
  let qec = (Rules1.compile Code.steane (Qppm_parse.parse_file text)).file in
  Expand_maintenance.explicit_maintenance := true;
  Fun.protect ~finally:(fun () -> Expand_maintenance.explicit_maintenance := false) @@ fun () ->
  Sysc.compile ~maintain:false ~keep_ir:true ~opts:[] ~machine ~spec_text qec

(* the first qubit of the block of every round the compiler adds, at n = 3 *)
let blocks (out : Compile_output.output) =
  let unit_ name = List.find (fun (u : Sysc_ir.unit_) -> u.uname = name) out.vsc in
  let found = ref [] in
  let rec go env (p : Sysc_ir.prog) =
    let value e = idx_eval (fun v -> Option.value ~default:0 (List.assoc_opt v env)) e in
    match p with
    | Skip | Op _ | Def _ | IDef _ -> ()
    | Seq (a, b) ->
        go env a;
        go env b
    | For (v, lo, hi, b) ->
        for k = value lo to value hi - 1 do
          go ((v, k) :: env) b
        done
    | Guard (_, b) | GuardNot (_, b) -> go env b
    | Cases (_, arms) -> List.iter (fun (_, b) -> go env b) arms
    | Call ("surfaceRound", block :: _) -> found := value block :: !found
    | Call (name, args) ->
        let callee = unit_ name in
        go
          (List.map2 (fun formal arg -> (formal, value arg)) callee.uformals args @ [ ("n", 3) ])
          callee.ubody
  in
  go [ ("n", 3) ] (List.find (fun (u : Sysc_ir.unit_) -> u.uprogram) out.vsc).ubody;
  List.sort compare !found

let () =
  let shifted = program ~formal:"" ~wire:string_of_int ~call:"pair() @ shift(2*i)" in
  let placed = program ~formal:"b" ~wire:(Printf.sprintf "b + %d") ~call:"pair(2*i) @ id()" in
  let rounds = blocks (compile shifted) in
  check "the program has idle blocks" (rounds <> []);
  check "no round leaves the register of 2n + 1 blocks" (List.for_all (fun q -> 0 <= q && q < 7 * 7) rounds);
  check "a shifted call maintains the blocks that a placed one does" (rounds = blocks (compile placed));
  Printf.printf "shifted maintenance: %d rounds, on the same blocks as with the place as an argument\n"
    (List.length rounds)
