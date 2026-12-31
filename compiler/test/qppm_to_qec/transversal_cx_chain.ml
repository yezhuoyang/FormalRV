(* `transversal-cx` (Alloc_covers.transversal_cx): the pass chain's CX between two data blocks of one
   code with one logical qubit, R1's rule of `transversal-gates` for a CX.

   On a source of one code the chain with `transversal-cx` prints the file R1 prints with
   `transversal-gates`, for one CX and for two CX gates from one control; without the option the
   chain's file holds no transversal statement. *)
open Formalrv_compile

let check what b =
  if not b then (
    Printf.printf "FAIL transversal cx chain: %s\n" what;
    exit 1)

let has s sub = Prog.contains_sub sub s

(* ppmc's CX(q[c], q[t]): three quarter rotations through ports a, a + 1, a + 2 and records m .. m + 5 *)
let cx (c : int) (t : int) (a : int) (m : int) : string list =
  let quarter ?(frame = true) axis a m =
    [
      Printf.sprintf "  prepare |Y+> -> anc[%d]" a;
      Printf.sprintf "  measure %s Z anc[%d] -> m[%d]" axis a m;
      Printf.sprintf "  measure X anc[%d] -> m[%d]" a (m + 1);
      Printf.sprintf "  when m[%d]:" m;
      "    frame " ^ axis;
      Printf.sprintf "  when m[%d]:" (m + 1);
      "    frame " ^ axis;
    ]
    @ if frame then [ "  frame " ^ axis ] else []
  in
  quarter ~frame:false (Printf.sprintf "Z q[%d] X q[%d]" c t) a m
  @ quarter (Printf.sprintf "Z q[%d]" c) (a + 1) (m + 2)
  @ quarter (Printf.sprintf "X q[%d]" t) (a + 2) (m + 4)

let source (gates : string list list) : string =
  String.concat "\n" ([ "code surface d=3"; "program[q: 3, c: 1]:" ] @ List.concat gates @ [ "" ])

let lowered (options : Optional_passes.t list) (backend : Qec_lowering.lowering) (text : string) : string =
  let all = Optional_passes.[ fuse_cx; transversal_cx; transversal_gates ] in
  let saved = List.map (fun (o : Optional_passes.t) -> (o, !(o.cell))) all in
  Fun.protect
    ~finally:(fun () -> List.iter (fun ((o : Optional_passes.t), v) -> o.cell := v) saved)
    (fun () ->
      List.iter (fun (o : Optional_passes.t) -> o.cell := List.memq o options) all;
      let surface = Code.resolve ~declared:[] "surface" 3 in
      let r = Qec_lowering.compile_with backend surface (Qppm_parse.parse_file text) in
      check "the source lowers" (r.Rules1.refusals = [] && r.unresolved = []);
      Qec_print.render r.file)

let () =
  let r1 = Qec_lowering.R1 "transversal cx chain" in
  let one = source [ cx 0 1 0 0 ] and two = source [ cx 0 1 0 0; cx 0 2 3 6 ] in
  List.iter
    (fun (name, text, gates) ->
      let chain = lowered Optional_passes.[ fuse_cx; transversal_cx ] Qec_lowering.Chain text in
      check
        (name ^ ": the chain writes the transversal gate, no product and no fresh block")
        (has chain "transversal CX LogicData[0] LogicData[1]"
        && (not (has chain "merge"))
        && not (has chain "|+>"));
      check
        (name ^ ": a round of each block a gate")
        (List.length (List.filter (fun l -> has l "extract ") (String.split_on_char '\n' chain)) = 2 * gates);
      check
        (name ^ ": the chain prints R1's file")
        (chain = lowered Optional_passes.[ fuse_cx; transversal_gates ] r1 text);
      check
        (name ^ ": without the option the chain writes no transversal gate")
        (not (has (lowered Optional_passes.[ fuse_cx ] Qec_lowering.Chain text) "transversal")))
    [ ("one CX", one, 1); ("two CX gates from one control", two, 2) ];
  print_endline
    "transversal cx chain: a CX between two blocks of one code is the transversal gate, as R1 writes it"
