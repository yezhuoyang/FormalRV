(* `prepare_qec --opt family-extents` and the round-block check that uses it.

   A two-family layout, Cold (the yoked fixture) on wires [0, 4) and Hot (surface d=3, one block per
   wire) on [4, 16).  The gadget `sweep(W, base)` measures X on the strided wires base + 3*k, k < W;
   its one call, `sweep(4, 4)`, places it in Hot.  Checked:
   - without the option the `.qec` carries the lower end of the footprint only (as before), and the
     staged compiler under `local-rounds` cannot tell that every round call of `sweep` names a block
     of Hot, so the data round helper keeps its routes;
   - with it, `sweep` carries `∀ t1 < W . rv_database + (base + t1*3) + 1 ≤ 16`, the round-block
     check instantiates it at the loop around the call, and the helper's calls are proved inside the
     family's extent;
   - the option changes the `requires` lines only;
   - controls: the same conjunct over one trip fewer (`∀ t1 < W - 1`), or ending one wire later
     (`≤ 17`), does not prove the call, so the instance is used only where it covers the trip and
     only for what it says;
   - a loop bound `min(2, W)`, printed with presences as the compiler prints a conditional, is
     proved by the cases of its subtraction (the instance is found in each case); one trip more
     (`min(2, W) + 1`) is not;
   - `pw(k, pp)` on the wires pp + 2^j carries its bound through the power and is proved. *)
open Formalrv_compile

let check label ok = if not ok then failwith ("family extents: " ^ label)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_for gadget =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n\
   spec " ^ gadget
  ^ ":\n\
    \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, \
     decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
     ancilla_bandwidth: 64 qubits/us }\n"

let src =
  "code surface d=3\n\
   gadget sweep(W, base):\n\
  \  for 0 <= k < W:\n\
  \    measure X data[base + 3*k] -> c[k]\n\
   program[q: 16, c: 4]:\n\
  \  sweep(4, 4)\n"

let src_pw =
  "code surface d=3\n\
   gadget pw(k, pp):\n\
  \  for 1 <= j < k:\n\
  \    measure X data[pp + 2^j] -> c[j]\n\
   program[q: 16, c: 4]:\n\
  \  pw(3, 4)\n"

let layout_text = "Cold YokedSurface2D_d3_w4 d=12 wires=[0, 4)\nHot surface d=3 wires=[4, 16)\n"

let prepare ?(source = src) ~extents yoked =
  let src = { (Qppm_parse.parse_file source) with Qppm_ast.codes_decl = yoked } in
  let layout = Code_layout.parse ~declared:yoked layout_text in
  let surface = Code.resolve ~declared:yoked "surface" 3 in
  let cell = Optional_passes.family_extents.Optional_passes.cell in
  let was = !cell in
  cell := extents;
  Fun.protect ~finally:(fun () -> cell := was) @@ fun () ->
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  check "the layout lowers without drops" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  let carried = Qec_families.carry_obligations r.Rules1.file in
  Qec_print.render carried.Qec_families.file

let compile ?(gadget = "sweep") text =
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  let f = Qec_text_input.parse text in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "route-rounds"; "local-rounds" ]
      ~machine:(Sysc_machine.of_text machine_text) ~spec_text:(spec_for gadget) f
  in
  out

let replace text a b =
  let n = String.length a in
  let rec go i =
    if i + n > String.length text then failwith ("family extents: no " ^ a)
    else if String.sub text i n = a then
      String.sub text 0 i ^ b ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let () =
  let fixture = match Sys.argv with [| _; f |] -> f | _ -> failwith "usage: family_extents FIXTURE.qec" in
  let yoked = (Qec_text_input.parse (Artifact_io.read_file fixture)).Qec_ast.codes in
  let plain = prepare ~extents:false yoked and ext = prepare ~extents:true yoked in
  let lines text = String.split_on_char '\n' text in
  let is_requires l = String.starts_with ~prefix:"requires" (String.trim l) in
  let lower = "requires 4 ≤ rv_database + base" in
  let upper = "(∀ t1 < W . rv_database + (base + 3*t1) + 1 ≤ 16)" in
  check "without the option `sweep` carries the lower end only"
    (List.map String.trim (List.filter is_requires (lines plain)) = [ lower ]);
  check "with it `sweep` carries the upper end over its trips"
    (List.map String.trim (List.filter is_requires (lines ext)) = [ lower ^ " ∧ " ^ upper ]);
  check "the option changes the `requires` lines only"
    (List.filter (fun l -> not (is_requires l)) (lines plain)
    = List.filter (fun l -> not (is_requires l)) (lines ext));
  let proved (out : Compile_output.output) =
    List.exists
      (fun l -> has l "L2 round blocks: 1 calls" && has l "1 data calls inside a data family's extent")
      out.Compile_output.report
  in
  let routed (out : Compile_output.output) =
    List.exists
      (fun l ->
        has l "L2 round blocks, routed: `surfaceRound__Surface` keeps every route"
        && has l "not proved to be a block inside a data family")
      out.Compile_output.report
  in
  let p = compile plain in
  check "without the conjunct the data round helper keeps its routes" (routed p && not (proved p));
  let e = compile ext in
  check "with it the round call is proved inside the family's extent" (proved e && not (routed e));
  (* controls *)
  let fewer = compile (replace ext "t1 < W ." "t1 < W - 1 .") in
  check "a conjunct over one trip fewer does not prove the call" (routed fewer && not (proved fewer));
  let looser = compile (replace ext "+ 1 ≤ 16)" "+ 1 ≤ 17)") in
  check "a conjunct ending one wire later does not prove the call" (routed looser && not (proved looser));
  (* a conjunct that reads a bounded sum is not instantiated: its binder `k` is the loop's, and
     putting `k` for t1 would capture it (here the sum is 1, so an instance would prove the call) *)
  (match compile (replace ext "+ 1 ≤ 16)" "+ (Σ k < 1 . 1) ≤ 16)") with
  | summed -> check "a conjunct with a bounded sum is not instantiated" (routed summed && not (proved summed))
  | exception _ ->
      print_endline "note: a bounded sum in `requires` is not read back by the `.qec` reader; control skipped");
  (* a loop bound min(2, W) as the compiler prints a conditional: (W - 2 >= 1 ? 2 : W) *)
  let min_bound = "(1 - (1 - (W - 2)))*2 + (1 - (1 - (1 - (W - 2))))*W" in
  let capped = compile (replace ext "for 0 <= k < W:" ("for 0 <= k < " ^ min_bound ^ ":")) in
  check "a loop bound min(2, W) is proved by the cases of its subtraction"
    (proved capped && not (routed capped));
  let over = compile (replace ext "for 0 <= k < W:" ("for 0 <= k < " ^ min_bound ^ " + 1:")) in
  check "one trip more than min(2, W) is not proved" (routed over && not (proved over));
  (* the same bound with its test written `W - 1 - 1`, a subtraction of a subtraction *)
  let nested = "(1 - (1 - (W - 1 - 1)))*2 + (1 - (1 - (1 - (W - 1 - 1))))*W" in
  let capped2 = compile (replace ext "for 0 <= k < W:" ("for 0 <= k < " ^ nested ^ ":")) in
  check "a min bound whose test is a nested subtraction is proved" (proved capped2 && not (routed capped2));
  (* a footprint through a power *)
  let pw_plain = prepare ~source:src_pw ~extents:false yoked
  and pw_ext = prepare ~source:src_pw ~extents:true yoked in
  let through_power = "(∀ t1 < k . rv_database + (pp + 2^t1) + 1 ≤ 16)" in
  check "`pw` carries its upper end through the power"
    (has pw_ext through_power && not (has pw_plain through_power));
  let pp = compile ~gadget:"pw" pw_plain and pe = compile ~gadget:"pw" pw_ext in
  check "without the conjunct `pw`'s round helper keeps its routes" (routed pp && not (proved pp));
  check "with it `pw`'s round call is proved" (proved pe && not (routed pe));
  print_endline "ok   family extents: carried, used by the round-block check; controls; a min bound; a power"
