(* `extractors` (`Extractor_records`; `Lp_extractor`; off by default): a word's fan-out
   from one control onto the set bits of a table's entry, measured by the merged code of the code's canonical
   extractor.

   The toy canonical lifted-product code [[100, 26, 4]] on a layout of 20 wires a block (its 20 canonical labels;
   the 6 residual logicals stay unused, and their conjugates cross the extractor's lines).  `fuse-cx` and
   `fuse-fanout` make the fan-out three measurements: Z Z of the control with a fresh encoded ancilla, X on the
   ancilla and on the entry's bits (a `mask=input` family merge), Z of the ancilla.  Checked:
   - off: the product goes through a cat (`cat-labels`), each member under its source cell;
   - on: the merge's extraction calls a round unit a slot, the ancilla's with its row resolved and the members'
     with gates under guard cells; C2 reads the units and runs the merge as emitted; a wider word takes no longer;
   - a product over more than four blocks is run at its first three slots;
   - two labels of the ancilla in the product, whose conjugate rows share qubits;
   - controls: a gate under the wrong guard cell, a guard cell flipped, the corrections left out: each refused. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n%!" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n%!" what)

let has = Prog.contains_sub

let cx_row w =
  let t = Printf.sprintf "%d-j" w in
  String.concat "\n"
    [
      "arrays  T\n\ngadget fan():";
      Printf.sprintf "  for 0 <= j < %d:\n    if (T[0] >> j) %% 2 = 1:" w;
      "      prepare |Y+> -> anc[3·j]";
      Printf.sprintf "      measure Z q[0] X q[%s] Z anc[3·j] -> m[6·j]" t;
      "      measure X anc[3·j] -> m[6·j+1]";
      "      when m[6·j]:";
      Printf.sprintf "        frame Z q[0] X q[%s]" t;
      "      when m[6·j+1]:";
      Printf.sprintf "        frame Z q[0] X q[%s]" t;
      "      prepare |Y+> -> anc[3·j+1]";
      "      measure Z q[0] Z anc[3·j+1] -> m[6·j+2]";
      "      measure X anc[3·j+1] -> m[6·j+3]";
      "      when m[6·j+2]:";
      "        frame Z q[0]";
      "      when m[6·j+3]:";
      "        frame Z q[0]";
      "      frame Z q[0]";
      "      prepare |Y+> -> anc[3·j+2]";
      Printf.sprintf "      measure X q[%s] Z anc[3·j+2] -> m[6·j+4]" t;
      "      measure X anc[3·j+2] -> m[6·j+5]";
      "      when m[6·j+4]:";
      Printf.sprintf "        frame X q[%s]" t;
      "      when m[6·j+5]:";
      Printf.sprintf "        frame X q[%s]" t;
      Printf.sprintf "      frame X q[%s]" t;
      "";
      Printf.sprintf "program[q: %d, c: 1]:\n  fan() @ id()\n" (w + 1);
    ]

let toy_canonical =
  match Lp_canonical.canonical ~pivots:[ 2; 3 ] (Lp_canonical.find_named "toy") with
  | Ok c -> c
  | Error m -> failwith m

let toy = Lp_canonical.block ~name:"Toy" ~d:4 toy_canonical

(* the fan-out lowered on the toy code, 20 wires a block, its family without rv_database *)
let qec_of w =
  let source = Qppm_parse.parse_file (cx_row w) in
  let catalog =
    Qec_text_input.parse
      (String.concat "\n"
         (("codes:" :: Qec_print.code_lines toy)
         @ [ ""; "program[LogicData: 1, c: 0, ancilla: 0] (Toy[1] LogicData):"; "  skip"; "" ]))
  in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl "Toy" 4 in
  let cells =
    [
      Optional_passes.fuse_cx.Optional_passes.cell;
      Optional_passes.fuse_fanout.Optional_passes.cell;
      Optional_passes.literal_families.Optional_passes.cell;
    ]
  in
  List.iter (fun c -> c := true) cells;
  Lowering_context.wires_per_block := Some 20;
  Fun.protect ~finally:(fun () ->
      List.iter (fun c -> c := false) cells;
      Lowering_context.wires_per_block := None)
  @@ fun () ->
  let r = Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source in
  let file, _ = Surgery_windows_pass.literal_families r.Rules1.file in
  (* the code's cyclic symmetry, which names its lift size and its canonical labels *)
  let file =
    {
      file with
      Qec_ast.fsurgery =
        Qec_ast.SSym (Lp_canonical.symmetry ~name:"sigma" ~code:"Toy" toy_canonical) :: file.Qec_ast.fsurgery;
    }
  in
  Qec_print.render file

(* the times of the study's machine (a gate 20 us, a measurement 400 us, a route 1 us) *)
let machine =
  String.concat ""
    [
      "machine { qubits: 100000000 total, factories: 2 total, max_parallel_gates: 100000000 total, decoders: \
       100000 total, ";
      "classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
       ancilla_bandwidth: 100000000 qubits/us, ";
      "gate1q_ns: 10000 ns, gate2q_ns: 20000 ns, measure_ns: 400000 ns, reset_ns: 100000 ns, \
       route_latency_ns: 1000 ns, ";
      "decoder_latency_ns: 1000000 ns, magic_state_latency_ns: 1000 ns, pauli_frame_update_ns: 1000 ns }\n";
    ]

let spec_text =
  String.concat ""
    (List.map
       (fun u ->
         Printf.sprintf
           "spec %s:\n\
           \  resource { qubits_min: 1 total, qubits: 100000000 total, runtime_min: 1 ns, runtime: \
            100000000000000 ns%s }\n"
           u
           (if u = "program" then ""
            else
              ", gates: 100000000 total, factories: 2 total, decoders: 100000 total, \
               classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
               ancilla_bandwidth: 100000000 qubits/us"))
       [ "fan"; "program" ])

(* `actual-services` and `call-windows`: a round unit's call is charged its own services and its accesses are
   placed at its own windows, so the slots' units of one round run together (without them one follows another) *)
let recipe =
  [
    "pack-calls";
    "pipeline-loops";
    "cat-checks";
    "layered-rounds";
    "route-rounds";
    "colour-rounds";
    "pack-loops";
    "adaptive-pitch";
    "independent-trips";
    "fan-ladders";
    "seam-layer";
    "cat-labels";
    "layered-windows";
    "actual-services";
    "call-windows";
  ]

let compile text opts =
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
      ~spec_text (Qec_text_input.parse text)
  in
  (Sys_render.render out.Compile_output.file, String.concat "\n" out.Compile_output.report)

let refused text opts = match compile text opts with exception e -> Some (Printexc.to_string e) | _ -> None
let lines s = String.split_on_char '\n' s

(* the X product and its split, with label 10 of the ancilla beside label 0 *)
let with_second_label text =
  let one = "X[LogicalAncilla[0][0]]" in
  let two = one ^ " X[LogicalAncilla[0][10]]" in
  Test_support.(
    text
    |> replace ("merged1 LogicDataMerged1 = merge " ^ one) ("merged2 LogicDataMerged1 = merge " ^ two)
    |> replace ("  " ^ one ^ " = split") ("  " ^ two ^ " = split"))

(* the span of the gadget, as its header states it *)
let span listing =
  List.find_map
    (fun l ->
      if String.starts_with ~prefix:"gadget fan[" l then Test_support.number_after ~unit:" ns" l " spans "
      else None)
    (lines listing)

let () =
  try
    let w30 = qec_of 30 in
    check
      "the fan-out is Z Z with an encoded ancilla, X on the ancilla and on the entry's bits, Z of the ancilla"
      (has "merge X[LogicalAncilla[0][0]] * PROD j from 0 to 30" w30
      && has "mask=input source c[rv_srcbase]" w30
      && has "over LogicData[0,3)" w30);
    let off, _ = compile w30 [] in
    check "off: the product goes through a cat, and no extractor's round unit is called"
      (has "rv_cat" off && not (has "extractorRound" off));
    let on, report = compile w30 [ "extractors" ] in
    check "on: the ancilla's slot has its row resolved in its unit, with the bridge to the next slot"
      (has "gadget extractorRoundX_port_l0_br[" on);
    check "on: the members' slots call the unit of gates under guard cells"
      (has "gadget extractorRoundX_bl[" on && has "when c[gbase" on);
    check "on: no member runs under its source cell"
      (has "when source c[" off && not (has "when source c[" on));
    check "on: the guards' cells are parities of source cells" (has "source c[" on && has "-> parity" on);
    check "on: C2 reads the round units and runs the merge as emitted"
      (has "C2 extractors:" report
      && has "1 merges measured through an extractor" report
      && not (has "at their first three" report));
    (* the code's 4 rounds: the product's rounds are the blocks' own, and the decodes after them are a larger
       part of so short a merge than of the study's 20 rounds *)
    (match (span off, span on) with
    | Some a, Some b -> Printf.printf "     the gadget takes %d ns, through the cat %d ns\n" b a
    | _ -> check "the gadget's span is stated" false);
    (* without `layered-windows` the option takes nothing *)
    let flat =
      Sysc.compile ~maintain:false ~keep_ir:false
        ~opts:(List.filter (fun o -> o <> "layered-windows") recipe @ [ "extractors" ])
        ~machine:(Sysc_machine.of_text machine) ~spec_text (Qec_text_input.parse w30)
    in
    check "without `layered-windows` the product goes through the cat"
      (not (has "extractorRound" (Sys_render.render flat.Compile_output.file)));
    (* a product over six blocks: run at its first three slots *)
    let w90 = qec_of 90 in
    let on90, report90 = compile w90 [ "extractors" ] in
    check "a word of 90 bits: five blocks of members, the inner ones through one unit with both bridges"
      (has "gadget extractorRoundX_blr[" on90);
    check "a word of 90 bits: the merge is run at its first three slots"
      (has "1 of them, of more than four blocks, at their first three" report90);
    (match (span on, span on90) with
    | Some a, Some b ->
        check
          (Printf.sprintf "60 more bits on three more blocks: the gadget takes %d ns, %d ns at 30 bits" b a)
          (b < a + (a / 20))
    | _ -> check "the gadget's span is stated" false);
    (* two labels of the ancilla: the product of their conjugates is what the merge keeps *)
    let _, report2 = compile (with_second_label w30) [ "extractors" ] in
    check "two labels of one block, whose conjugate rows share qubits: C2 runs the merge as emitted"
      (has "1 merges measured through an extractor" report2);
    (* controls *)
    let plant n = Unix.putenv "SYSC_EXTRACTOR_PLANT" (string_of_int n) in
    Fun.protect ~finally:(fun () -> plant 0) @@ fun () ->
    plant 1;
    check "control: a gate under the wrong guard cell is refused by the reading of the unit"
      (match refused w30 [ "extractors" ] with Some m -> has "extractorRoundX" m | None -> false);
    plant 2;
    check "control: a guard cell flipped is refused by the run of the merge"
      (match refused w30 [ "extractors" ] with
      | Some m -> has "the merge `LogicDataMerged1`" m
      | None -> false);
    plant 3;
    check "control: the merge without its corrections is refused by the run"
      (match refused w30 [ "extractors" ] with Some m -> has "is not kept" m | None -> false)
  with e -> check ("extractors: " ^ Printexc.to_string e) false

let () =
  if !fails > 0 then (
    Printf.printf "%d failed\n" !fails;
    exit 1)
  else print_endline "extractor_merge: all checks passed"
