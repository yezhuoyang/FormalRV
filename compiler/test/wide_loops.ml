(* `wide-loops` (staged option): the pipeliner takes a loop body of up to 1,024 items.

   The pipeliner overlaps the trips of a loop when no two of them conflict.  It compares the items
   of two trips pair by pair, so a body of more than 256 items was left as it is: one trip after
   another.  The option raises the bound to 1,024.

   The program: a loop of four trips; each trip takes a |T> state from a factory (135,000 ns) and
   measures it against [merges] data qubits of its own, one merge after another.  The trips touch
   different blocks, and the machine has four factories and decoders to spare, so four trips may
   be in flight and the least period is a quarter of a trip.
   Checked:
   - with 12 merges a trip is 171 items: its trips run a quarter of a trip apart with the option
     and without it, and the two listings are the same;
   - with 20 merges a trip is 275 items: without the option its trips run one after another (the
     period is the trip's 668,750 ns), with it a quarter of a trip apart (167,188 ns), and nothing
     else of the listing changes;
   - nothing changes without `pipeline-loops`.
   (Gidney2025's power product: an AND of 496 items ran every 215,450 ns, a whole trip, where its
   trips do not conflict at half that distance.) *)
open Formalrv_compile
open Sys_ast

let check label ok = if not ok then (Printf.printf "FAIL wide loops: %s\n" label; exit 1)

let machine_text = String.concat "" [
  "machine { qubits: 1000000 total, factories: 4 total, max_parallel_gates: 100000 total, ";
  "decoders: 100000 total, classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 10000 qubits/us, ";
  "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, ";
  "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
  "pauli_frame_update_ns: 25 ns }\n\n";
  "spec factory:\n";
  "  resource { output_qubits: 9 total, workspace_qubits: 40 total, latency: 135000 ns, gates: 8 total, decoders: 1 total, ";
  "classical_data_bandwidth: 16 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n" ]
let spec_text =
  "spec program:\n  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

(* four trips; trip t takes one |T> state into anc[t] and measures it against its own data qubits
   q[merges·t ..], one merge after another; its outcomes are c[(merges + 1)·t ..] *)
let src (merges : int) : string =
  let c = merges + 1 in
  String.concat "\n"
    ([ "code surface d=3"; Printf.sprintf "program[q: %d, c: %d]:" (4 * merges) (4 * c); "  for 0 <= t < 4:"
     ; "    prepare |T> -> anc[t]" ]
     @ List.init merges (fun i ->
         Printf.sprintf "    measure Z q[%d·t+%d] Z anc[t] -> c[%d·t+%d]" merges i c i)
     @ [ Printf.sprintf "    measure X anc[t] -> c[%d·t+%d]" c merges; "" ])

let qec (merges : int) : string =
  let src = Qppm_parse.parse_file (src merges) in
  let layout = Code_layout.parse ~declared:[] (Printf.sprintf "Hot surface d=3 wires=[0, %d)\n" (4 * merges)) in
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  check "the program lowers without drops" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file

let compile opts text =
  let text = String.concat "\n" (List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
      (String.split_on_char '\n' text)) in
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
     (Qec_text_input.parse text)).Sysc.file

let lit (e : Gexpr.idx) : int =
  match Gexpr.fold e with Gexpr.Lit n -> n | e -> Printf.printf "FAIL wide loops: not a number: %s\n" (Gexpr.pp e); exit 1

(* the period of the program's loop over `t`, and the listing with that period replaced by 0 *)
let trips (f : sys_file) : int * string =
  let period = ref None in
  let rec strip : prog -> prog = function
    | ForRange ("t", lo, hi, per, b) -> period := Some (lit per); ForRange ("t", lo, hi, Gexpr.Lit 0, b)
    | Seq (a, b) -> let a = strip a in Seq (a, strip b)
    | p -> p in
  let body = strip f.body in
  match !period with
  | Some p -> (p, render { f with body })
  | None -> Printf.printf "FAIL wide loops: the program has no loop over t at its top\n"; exit 1

let () =
  let base = [ "pack-calls"; "pack-loops"; "pipeline-loops" ] in
  (* a trip under the bound *)
  let small = qec 12 in
  let plain = compile base small and wide = compile (base @ [ "wide-loops" ]) small in
  check "12 merges: the trips are a quarter of a trip apart without the option (117,288 ns)" (fst (trips plain) = 117288);
  check "12 merges: the option changes nothing" (render wide = render plain);
  (* a trip over it *)
  let large = qec 20 in
  let plain = compile base large and wide = compile (base @ [ "wide-loops" ]) large in
  let p0, rest0 = trips plain and p1, rest1 = trips wide in
  check "20 merges: without the option the trips run one after another (668,750 ns, a whole trip)" (p0 = 668750);
  check "20 merges: with it they are a quarter of a trip apart (167,188 ns)" (p1 = (668750 + 3) / 4 && p1 = 167188);
  check "20 merges: nothing but the loop's period changes" (rest1 = rest0);
  check "nothing changes without `pipeline-loops`"
    (render (compile [ "pack-calls"; "pack-loops"; "wide-loops" ] large) = render (compile [ "pack-calls"; "pack-loops" ] large));
  print_endline
    "wide loops: a loop whose trip is 275 items ran one trip after another; with the option its trips are a quarter \
     of a trip apart, as those of a trip of 171 items are without it; nothing else changes"
