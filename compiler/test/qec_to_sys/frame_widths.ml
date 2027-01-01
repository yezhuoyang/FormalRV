(* `frame-widths` (Expand_ladders.frame_widths; off by default): a frame helper reads a record band of the width its
   caller has, a number, in place of a band whose width is the formal `n0`.

   A gadget that measures four wires and updates the frame of each wire on its outcome, on the toy canonical
   lifted-product code [[100, 26, 4]] with 20 wires a block: the wire is `a + j`, so the label is
   symbolic and the update is a call of the frame helper.  The program calls the gadget on block 0 and on block 1.
   Checked:
   - off: the helper is `logicalFrameX_c(sel, dbase, r0, n0)`; its update's classical traffic is not a number, the
     gadget is reserved at the machine's classical bandwidth, and the two calls follow one another;
   - on: the helper is `logicalFrameX_c2(sel, dbase, r0)` and reads `c[r0:r0 + 1]`; the two calls, on two blocks,
     start together;
   - the listing's check of a helper (L1) reads the new form: a helper whose update reads a band of another base
     than `r0`, of a width that is not a number, or of no width, is refused. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n%!" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n%!" what)

let has = Prog.contains_sub

let source =
  String.concat "\n"
    [
      "gadget g(a):";
      "  for 0 <= j < 4:";
      "    measure Z q[a+j] -> m[j]";
      "    when m[j]:";
      "      frame X q[a+j]";
      "";
      "program[q: 40, c: 1]:";
      "  g(0) @ id()";
      "  g(20) @ id()";
      "";
    ]

let toy =
  let c =
    match Lp_canonical.canonical ~pivots:[ 2; 3 ] (Lp_canonical.find_named "toy") with
    | Ok c -> c
    | Error m -> failwith m
  in
  Lp_canonical.block ~name:"Toy" ~d:4 c

let qec =
  let source = Qppm_parse.parse_file source in
  let catalog =
    Qec_text_input.parse
      (String.concat "\n"
         (("codes:" :: Qec_print.code_lines toy)
         @ [ ""; "program[LogicData: 1, c: 0, ancilla: 0] (Toy[1] LogicData):"; "  skip"; "" ]))
  in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let declared = Code.resolve ~declared:source.Qppm_ast.codes_decl "Toy" 4 in
  Lowering_context.wires_per_block := Some 20;
  Fun.protect ~finally:(fun () -> Lowering_context.wires_per_block := None) @@ fun () ->
  Qec_print.render (Qec_lowering.compile_with (Qec_lowering.R1 "test") declared source).Rules1.file

let machine =
  String.concat ""
    [
      "machine { qubits: 100000000 total, factories: 2 total, max_parallel_gates: 100000000 total, decoders: \
       100000 total, ";
      "classical_data_bandwidth: 100000000 bits/us, qubit_routing_bandwidth: 100000000 qubits/us, \
       ancilla_bandwidth: 100000000 qubits/us, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 475 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 100000 ns, pauli_frame_update_ns: 40 ns }\n";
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
       [ "g"; "program" ])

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
    "actual-services";
  ]

let compile_file opts =
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts:(recipe @ opts) ~machine:(Sysc_machine.of_text machine)
     ~spec_text (Qec_text_input.parse qec))
    .Compile_output.file

let compile opts = Sys_render.render (compile_file opts)
let lines s = String.split_on_char '\n' s

(* the start times of the program's calls of the gadget, in order *)
let starts listing =
  let rec after_program = function
    | [] -> []
    | l :: rest -> if String.length l >= 7 && String.sub l 0 7 = "program" then rest else after_program rest
  in
  List.filter_map
    (fun l -> if not (has "call g" l) then None else Scanf.sscanf_opt (String.trim l) "@%d ns" (fun t -> t))
    (after_program (lines listing))

let () =
  try
    check "the update of a symbolic wire's frame is a conditional frame on a record band"
      (has "frame on c[" qec);
    let off = compile [] in
    check "off: the helper takes the band's width as a formal"
      (has "gadget logicalFrameX_c[" off && has "(sel, dbase, r0, n0)" off);
    (match starts off with
    | [ a; b ] -> check "off: the gadget's calls follow one another" (a = 0 && b > 0)
    | l -> check (Printf.sprintf "off: two calls of the gadget (%d found)" (List.length l)) false);
    let on = compile [ "frame-widths" ] in
    check "on: the helper is the one of the band's width, without the formal"
      (has "gadget logicalFrameX_c2[" on && has "(sel, dbase, r0)" on && not (has "n0" on));
    check "on: its update reads the band of that width from the base it is passed"
      (has "c[r0:r0 + 1] -> pauli_frame_update" on);
    (match starts on with
    | [ a; b ] -> check "on: the gadget's calls on two blocks start together" (a = 0 && b = 0)
    | l -> check (Printf.sprintf "on: two calls of the gadget (%d found)" (List.length l)) false);
    (* the listing's check of the helper (L1), on the compiled listing and with a read of the helper replaced *)
    let file = compile_file [ "frame-widths" ] in
    let helper = "logicalFrameX_c2" in
    let rec map_reads f (p : Sys_ast.prog) : Sys_ast.prog =
      match p with
      | Sys_ast.Op o -> Sys_ast.Op { o with Sys_ast.reads = List.map f o.Sys_ast.reads }
      | Sys_ast.Seq (a, b) -> Sys_ast.Seq (map_reads f a, map_reads f b)
      | Sys_ast.Case (e, arms) -> Sys_ast.Case (e, List.map (fun (k, b) -> (k, map_reads f b)) arms)
      | p -> p
    in
    let planted f =
      {
        file with
        Sys_ast.gadgets =
          List.map
            (fun (g : Sys_ast.gadget) ->
              if g.Sys_ast.gname = helper then { g with Sys_ast.gbody = map_reads f g.Sys_ast.gbody } else g)
            file.Sys_ast.gadgets;
      }
    in
    let checked file =
      match
        Helper_check.templates ~only:[ helper ] ~machine:(Sysc_machine.of_text machine) ~code:toy file
      with
      | exception Listing_walk.Refusal m -> Some m
      | t -> if t.Helper_check.alternatives > 0 then None else Some "no alternative was checked"
    in
    check "the listing's check reads every alternative of the helper of a width" (checked file = None);
    let refused what f =
      check what
        (match checked (planted f) with Some m -> has "is not the band the caller passes" m | None -> false)
    in
    refused "a helper that reads a band of another base is refused" (fun (r : Sys_ast.rec_band) ->
        { r with Sys_ast.rbase = Gexpr.Add (r.Sys_ast.rbase, Gexpr.Lit 1) });
    refused "a helper that reads a band of a width that is not a number is refused"
      (fun (r : Sys_ast.rec_band) -> { r with Sys_ast.rlen = Gexpr.Var "sel" });
    refused "a helper that reads a band of no width is refused" (fun (r : Sys_ast.rec_band) ->
        { r with Sys_ast.rlen = Gexpr.Lit 0 })
  with e -> check ("frame-widths: " ^ Printexc.to_string e) false

let () =
  if !fails > 0 then (
    Printf.printf "%d failed\n" !fails;
    exit 1)
  else print_endline "frame_widths: all checks passed"
