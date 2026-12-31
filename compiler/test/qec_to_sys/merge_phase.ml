(* A merge's extraction may select a check phase, and the lowering option `merge-phase`.

   A code may declare check phases, each with its period (YOKED_COLD_STORAGE_PROPOSAL.md, P1): the
   yoked fixture measures its 128 inner checks every round and its 14 outer checks every 312
   rounds.  A merge's extraction measured every check of every parent block in each of its rounds,
   so a copy between a yoked block and a plain patch ran the outer checks in every round.  With
   `phase=NAME` on a merge's extraction, each parent whose code declares check phases is extracted
   in that phase, and a parent whose code declares none in full (`Code.parent_phase`); the block's
   other phases stay on their own period.  The option `merge-phase` of `prepare_qec` emits it,
   under a layout, with the phase of period one.

   A two-family layout, Cold (the yoked fixture) on wires [0, 4) and Hot (surface d=3) on
   [4, 16); the program measures Z of a cold logical with Z of a hot one.  Checked:
   - the rule: the phase of period one, the phase of a phased and of an unphased parent, an
     undeclared phase;
   - without the option the `.qec` is as it was: 12 rounds of 142 + 8 checks; with it the
     extraction says `phase=inner` and its bands hold 12 rounds of 128 + 8;
   - the text round trip, and the reader's refusals: a phase no parent declares, a phase on a merge
     of unphased parents;
   - the staged compiler calls the inner round helper of the yoked block and the whole helper of
     the surface patch, 12 times each, and the listing checks pass; without the phase it calls
     the yoked block's whole helper. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL merge phase: %s\n" label;
    exit 1)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let count text needle =
  let n = String.length needle in
  let rec go i acc =
    if i + n > String.length text then acc
    else go (i + 1) (if String.sub text i n = needle then acc + 1 else acc)
  in
  go 0 0

let raises f = match f () with _ -> false | exception _ -> true

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 100000 total, ";
      "decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 10000 \
       qubits/us, ";
      "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

let src = "code surface d=3\nprogram[q: 16, c: 1]:\n  measure Z data[1] Z data[5] -> c[0]\n"
let layout_text = "Cold YokedSurface2D_d3_w4 d=12 wires=[0, 4)\nHot surface d=3 wires=[4, 16)\n"

let prepare ~phase yoked =
  let src = { (Qppm_parse.parse_file src) with Qppm_ast.codes_decl = yoked } in
  let layout = Code_layout.parse ~declared:yoked layout_text in
  let surface = Code.resolve ~declared:yoked "surface" 3 in
  let cell = Optional_passes.merge_phase.Optional_passes.cell in
  let was = !cell in
  cell := phase;
  Fun.protect ~finally:(fun () -> cell := was) @@ fun () ->
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  check "the layout lowers without drops" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file

let compile text =
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "route-rounds"; "colour-rounds" ]
    ~machine:(Sysc_machine.of_text machine_text) ~spec_text (Qec_text_input.parse text)

let replace text a b =
  let n = String.length a in
  let rec go i =
    if i + n > String.length text then failwith ("merge phase: no " ^ a)
    else if String.sub text i n = a then
      String.sub text 0 i ^ b ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let () =
  let fixture =
    match Sys.argv with [| _; f |] | [| _; f; _ |] -> f | _ -> failwith "usage: merge_phase FIXTURE.qec"
  in
  let codes = (Qec_text_input.parse (Artifact_io.read_file fixture)).Qec_ast.codes in
  let yoked = List.find (fun (c : Code.block) -> c.Code.phases <> []) codes in
  let surface = Code.resolve ~declared:codes "surface" 3 in
  (* the rule *)
  check "the phase of period one is `inner`" (Code.round_phase yoked = Some "inner");
  check "an unphased code has none" (Code.round_phase surface = None);
  check "a phased parent is extracted in the phase" (Code.parent_phase yoked (Some "inner") = Some "inner");
  check "an unphased parent is extracted in full" (Code.parent_phase surface (Some "inner") = None);
  check "no phase is every check" (Code.parent_phase yoked None = None);
  check "a phase the phased code does not declare is an error"
    (raises (fun () -> Code.parent_phase yoked (Some "seam")));
  (* the lowering *)
  let plain = prepare ~phase:false codes and phased = prepare ~phase:true codes in
  if Array.length Sys.argv > 2 then (
    print_endline plain;
    print_endline phased);
  let whole = 12 * (142 + 8) and inner = 12 * (128 + 8) in
  check "without the option the merge extracts every check of both parents"
    (has plain (Printf.sprintf "rounds=12 using ancilla[25,%d) -> syndrome[0,%d)" (25 + whole) whole)
    && not (has plain "phase="));
  check "with it the extraction selects the inner phase, in bands of 12 rounds of 128 + 8"
    (has phased
       (Printf.sprintf "phase=inner rounds=12 using ancilla[25,%d) -> syndrome[0,%d)" (25 + inner) inner)
    && has phased (Printf.sprintf "decode rounds=12 syndrome[0,%d)" inner));
  check "one extraction is phased" (count phased "phase=inner" = 1);
  (* the reader *)
  check "print-parse-print is the identity" (Qec_print.render (Qec_text_input.parse phased) = phased);
  let refused needle t =
    match Qec_text_input.parse t with _ -> false | exception Qec_text_operands.Error m -> has m needle
  in
  check "a phase the yoked parent does not declare is refused"
    (refused "declares no check phase `seam`" (replace phased "phase=inner" "phase=seam"));
  let rec replace_all text a b = if has text a then replace_all (replace text a b) a b else text in
  check "a phase on a merge of unphased parents is refused"
    (refused "none of whose parents' codes declares check phases"
       (replace_all phased "Z[Cold[0][1]] Z[Hot[1][0]]" "Z[Hot[0][0]] Z[Hot[1][0]]"));
  (* the staged compiler *)
  let calls (out : Compile_output.output) name =
    count (Sys_render.render out.Compile_output.file) ("call " ^ name ^ "(")
  in
  let p = compile plain and q = compile phased in
  if Array.length Sys.argv > 2 then print_endline (Sys_render.render q.Compile_output.file);
  check "without the phase the merge's rounds call the yoked block's whole helper"
    (calls p "surfaceRound__YokedSurface2D_d3_w4" >= 1
    && calls p "surfaceRound__YokedSurface2D_d3_w4__inner" = 0);
  check "with it they call the inner helper of the yoked block and the whole helper of the surface patch"
    (calls q "surfaceRound__YokedSurface2D_d3_w4__inner" >= 1
    && calls q "surfaceRound__YokedSurface2D_d3_w4" = 0
    && calls q "surfaceRound__Surface" = calls p "surfaceRound__Surface"
    && calls q "surfaceRound__Surface" >= 1);
  print_endline
    "merge phase: with the option a merge of a yoked block and a surface patch extracts the block's inner \
     phase and the patch in full; the reader, the lowering's bands and the staged compiler's round calls \
     agree"
