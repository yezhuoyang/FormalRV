(* Synthesized rotations in a multi-code file.

   Under a layout the synthesis items (`--opt synth-rotations`, Rotation_synthesis) have no call
   site in the program: the staged compiler calls them from its word walks.  Clone_by_family
   copies them per family of the rotation axes that use them, each copy addressed family-locally
   (wire w of F is F's block w / k, logical w mod k), and the staged compiler calls the walk of the
   axis' family with each factor's family-local flat wire.

   Checked, on a two-family program (Hot: surface d=3, k=1; Cold: the yoked fixture
   YokedSurface2D_d3_w4, k=2) with one rotation on a Hot wire in the program body and one on Cold
   wires inside a gadget placed by a shifted call:
   - prepare (as `prepare_qec --layout --opt synth-rotations`): the items are copied per family,
     the sources dropped, each copy addressed family-locally with its precondition `w0 + 1 <= k*blocks`
     as a `requires`; the `.qec` round trips;
   - staged compile (as `qec_sys_staged`): one walk per (sign, shape, family), each calling its own
     family's copies; the rotations call them with the family-local wire and data base 0;
   - refusals: an axis over two families, at prepare and (a hand-edited `.qec`) in the staged
     compiler;
   - one code (no layout): the items and walks keep their names. *)
open Formalrv_compile

let failures = ref 0

let check label ok =
  if not ok then (
    incr failures;
    Printf.printf "FAIL: %s\n%!" label)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let replace_first text needle by =
  let n = String.length needle in
  let rec go i =
    if i + n > String.length text then text
    else if String.sub text i n = needle then
      String.sub text 0 i ^ by ^ String.sub text (i + n) (String.length text - i - n)
    else go (i + 1)
  in
  go 0

let refused_with label needle f =
  match f () with
  | _ -> check (label ^ ": should be refused") false
  | exception Lowering_context.Refuse1 m -> check (label ^ ": " ^ m) (has m needle)
  | exception Sysc_ir.Refused m -> check (label ^ ": " ^ m) (has m needle)
  | exception Failure m -> check (label ^ ": " ^ m) (has m needle)

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
      "spec factory:\n\
      \  resource { output_qubits: 9 total, workspace_qubits: 200 total, latency: 23000 ns, gates: 8 total, ";
      "decoders: 1 total, classical_data_bandwidth: 16 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n";
    ]

let spec_text (names : string list) =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"
  ^ String.concat ""
      (List.map
         (fun n ->
           Printf.sprintf
             "spec %s:\n\
             \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 \
              total, decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 \
              qubits/us, ancilla_bandwidth: 64 qubits/us }\n"
             n)
         names)

let rot sign e w =
  Printf.sprintf
    "ppmrot(%spi/2^(%s)) Z q[%s] with tSynth[%s] magic states anc[0,synthAnc[%s]) c[0,synthBits[%s])" sign e w
    e e e

let gadget = "gadget coldrot(n):\n  for 0 <= i < n:\n    " ^ rot "" "i+4" "i" ^ "\n"
let body = "  " ^ rot "-" "5" "1" ^ "\n  coldrot(2) @ shift(2)\n"
let multi_src = "code surface d=3\n" ^ gadget ^ "program[q: 6, c: 2]:\n" ^ body
let single_src = "code surface d=3\n" ^ gadget ^ "program[q: 4, c: 2]:\n" ^ body

let span_src =
  "code surface d=3\n\
   program[q: 6, c: 2]:\n\
  \  ppmrot(pi/2^5) Z q[1] Z q[2] with tSynth[5] magic states anc[0,synthAnc[5]) c[0,synthBits[5])\n"

let layout_text = "Hot surface d=3 wires=[0, 2)\nCold YokedSurface2D_d3_w4 d=12 wires=[2, 6)\n"
let synth (src : Qppm_ast.qppm_file) = fst (Rotation_synthesis.apply src)

let prepare ?layout yoked surface text =
  let src = synth { (Qppm_parse.parse_file text) with Qppm_ast.codes_decl = yoked } in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ?layout surface src in
  check "the program lowers without refusals or drops"
    (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
  Qec_print.render r.Rules1.file

let staged text =
  let f = Qec_text_input.parse text in
  let names = List.map (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname) f.Qec_ast.gadgets in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine_text)
      ~spec_text:(spec_text names) f
  in
  Sys_render.render out.Compile_output.file

let () =
  let fixture = match Sys.argv with [| _; f |] -> f | _ -> failwith "usage: synth_multicode FIXTURE.qec" in
  let yoked = (Qec_text_input.parse (Artifact_io.read_file fixture)).Qec_ast.codes in
  let surface = Code.resolve ~declared:yoked "surface" 3 in
  let layout = Code_layout.parse ~declared:yoked layout_text in
  (* ---- the clone pass ---- *)
  let src = synth { (Qppm_parse.parse_file multi_src) with Qppm_ast.codes_decl = yoked } in
  let cloned, log = Clone_by_family.apply layout src in
  let names = List.map (fun (g : Qppm_ast.gadget) -> g.gname) cloned.gadgets in
  let items neg = List.map (Rotation_synthesis.item_name "Z") (Rotation_synthesis.codes neg) in
  check "every source item is dropped"
    (List.for_all (fun n -> not (List.mem n names)) (items true @ items false));
  check "the positive rotation (Cold) has its items copied in Cold"
    (List.for_all
       (fun c -> List.mem (Rotation_synthesis.family_item_name "Z" c "Cold") names)
       (Rotation_synthesis.codes false));
  check "the negative rotation (Hot) has its items copied in Hot"
    (List.for_all
       (fun c -> List.mem (Rotation_synthesis.family_item_name "Z" c "Hot") names)
       (Rotation_synthesis.codes true));
  check "no copy for a family no rotation of that sign uses"
    (not
       (List.exists
          (fun c ->
            List.mem (Rotation_synthesis.family_item_name "Z" c "Hot") names
            && not (List.mem c (Rotation_synthesis.codes true)))
          (Rotation_synthesis.codes false)));
  check "a copy is a renaming: its source's parameters and body"
    (List.for_all
       (fun (g : Qppm_ast.gadget) ->
         match List.assoc_opt g.gname !Clone_by_family.family_local with
         | None -> true
         | Some _ -> (
             match
               List.find_opt
                 (fun (s : Qppm_ast.gadget) -> s.gname = Code_layout.origin_of g.gname)
                 src.gadgets
             with
             | Some s -> s.gparams = g.gparams && s.gbody = g.gbody
             | None -> false))
       cloned.gadgets);
  check "the log names the copies" (List.exists (fun l -> has l "synthItemZ5__Hot") log);
  let one_code = synth (Qppm_parse.parse_file single_src) in
  let none, nlog = Clone_by_family.apply layout { one_code with Qppm_ast.gadgets = []; prog_body = None } in
  check "a file without items comes back physically unchanged" (nlog = [] && none.Qppm_ast.gadgets = []);
  (* ---- prepare ---- *)
  let text = prepare ~layout yoked surface multi_src in
  check "the .qec round trips" (Qec_print.render (Qec_text_input.parse text) = text);
  check "a Hot copy addresses Hot's wire w0 as block w0" (has text "frame Z[Hot[w0][0]]");
  check "a Cold copy addresses Cold's wire w0 as block w0/2, logical w0%2" (has text "Z[Cold[w0/2][w0%2]]");
  check "a copy states its precondition: its wire lies in its family"
    (has text "gadget synthItemZ5__Hot[" && has text "requires w0 + 1 ≤ 2" && has text "requires w0 + 1 ≤ 4");
  check "no copy reads the data base" (not (has text "[rv_database + w0]"));
  (* ---- staged ---- *)
  let sys = staged text in
  check "one walk per family: synthRotpZ__Cold" (has sys "gadget synthRotpZ__Cold[");
  check "one walk per family: synthRotnZ__Hot" (has sys "gadget synthRotnZ__Hot[");
  check "no walk without a family" ((not (has sys "gadget synthRotpZ[")) && not (has sys "gadget synthRotnZ["));
  check "the Cold walk calls the Cold copies"
    (has sys "call synthItemZ4__Cold(" && not (has sys "call synthItemZ4__Hot("));
  check "the Hot walk calls the Hot copies" (has sys "call synthItemZ5__Hot(");
  check "the Hot rotation calls its walk with Hot wire 1 and data base 0"
    (has sys "call synthRotnZ__Hot(5, 1, 0,");
  check "the Cold rotation calls its walk with its Cold-local wire (data base + i - 2) and data base 0"
    (has sys "call synthRotpZ__Cold(i + 4, rv_database + i - 2, 0,"
    || has sys "call synthRotpZ__Cold(i + 4, i + rv_database - 2, 0,");
  (* ---- refusals ---- *)
  refused_with "prepare: an axis over two families" "has its axis over the families Cold, Hot" (fun () ->
      prepare ~layout yoked surface span_src);
  let mixed =
    replace_first text "ppmrot(-pi/2^5) Z[Hot[1][0]]" "ppmrot(-pi/2^5) Z[Hot[1][0]] Z[Cold[0][0]]"
  in
  check "the hand-edited .qec has a two-family axis" (mixed <> text);
  refused_with "staged: an axis over two families" "spans the families Cold, Hot" (fun () -> staged mixed);
  (* ---- one code ---- *)
  let one = prepare yoked surface single_src in
  check "one code: the items keep their names and read the data base"
    (has one "gadget synthItemZ5[" && has one "LogicData[rv_database + w0][0]" && not (has one "__"));
  let sys1 = staged one in
  check "one code: one walk per sign and shape, no family suffix"
    (has sys1 "gadget synthRotpZ[" && has sys1 "gadget synthRotnZ[" && has sys1 "call synthItemZ5(");
  if !failures > 0 then (
    Printf.printf "%d failures\n" !failures;
    exit 1)
  else print_endline "synthesized rotations in a multi-code file: all checks passed"
