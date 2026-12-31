(* A literal layout of several codes: families, transfers, reset-reads and refusals. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Layout_fixtures

let rejected name f =
  let refused =
    try
      f ();
      false
    with Code_layout.Invalid _ | Qec_families.Invalid _ | Lowering_context.Refuse1 _ -> true
  in
  check name refused;
  incr refusals

let rec map_statements f = function
  | Stmt s -> Stmt (f s)
  | Seq (a, b) -> Seq (map_statements f a, map_statements f b)
  | ForRange (v, l, h, b) -> ForRange (v, l, h, map_statements f b)
  | Guard (g, b) -> Guard (g, map_statements f b)
  | p -> p

let data_width qec = (Sys_statevector.compile qec).Sys_ast.ftotals.t_data

let () =
  let result = Rules1.compile ~layout Code.steane source in
  check "no dropped operations" (result.refusals = [] && drops_lost result.drops = 0 && result.unresolved = []);
  let text = Qec_print.render result.file in
  let parsed = Qec_text_input.parse text in
  check "deterministic text roundtrip" (Qec_print.render parsed = text);
  let fs = Qec_families.admit parsed in
  check "complete disjoint physical footprint" (Qec_families.physical_width fs = Lit 39);
  check "processor follows two seven-qubit memory blocks" ((Qec_families.find fs "Processor").base = Lit 14);
  let first =
    List.find_map (function MergeOp (t, Some m) -> Some (t, m) | _ -> None) (statements parsed.body)
    |> Option.get
  in
  let target, merged = first in
  check "source operands keep different code families"
    (List.map (fun f -> f.lfam) target = [ "Memory"; "Processor" ]);
  check "surgery uses maximum participating distance" (merged.mout.hi = Lit 10);
  check "weighted parent checks: (6+24)*5"
    (List.exists
       (function Extract (Lit 5, Some s) -> fold (Sub (s.edst.hi, s.edst.lo)) = Lit 150 | _ -> false)
       (statements parsed.body));
  let sys = Sys_statevector.compile parsed in
  check "system data bound retains both widths" (sys.Sys_ast.ftotals.t_data = Lit 39);
  List.iter
    (fun text -> rejected "invalid layout rejected" (fun () -> ignore (Code_layout.parse ~declared:[] text)))
    [
      "A steane d=3 wires=[0,2)\nB surface d=3 wires=[1,3)";
      "A steane d=3 wires=[0,1)\nB surface d=3 wires=[2,3)";
      "A steane d=3 wires=[0,1)\nA surface d=3 wires=[1,3)";
      "LogicalAncilla steane d=3 wires=[0,3)";
    ];
  rejected "layout does not silently resize the source" (fun () ->
      ignore (Rules1.compile ~layout Code.steane { source with prog_qubits = Some (Lit 4) }));
  rejected "AST entry point validates mapping ranges" (fun () ->
      ignore (Rules1.compile ~layout:[ { (List.hd layout) with lo = Lit 1 } ] Code.steane source));
  rejected "AST entry point refuses an empty mapping" (fun () ->
      ignore (Rules1.compile ~layout:[] Code.steane source));
  rejected "a witness is not a family-containment proof" (fun () ->
      ignore (Code_layout.resolve layout ~binders:[] (Var "i")));
  rejected "loops crossing family boundaries need specialization" (fun () ->
      ignore (Code_layout.resolve layout ~binders:[ ("i", Lit 0, Lit 3) ] (Var "i")));
  List.iter
    (fun file -> rejected "invalid mapped QEC rejected" (fun () -> ignore (Qec_families.admit file)))
    [
      { parsed with prog_q = Some (Lit 2) };
      { parsed with codes = [ Code.steane ] };
      {
        parsed with
        body =
          Stmt
            (Frame
               [
                 {
                   lfam = "Processor";
                   patch = Lit 1;
                   logical = Lit 0;
                   lkind = Qppm_ast.X;
                   bound_depth = 0;
                   lsel = None;
                 };
               ]);
      };
      {
        parsed with
        body =
          Stmt
            (Frame
               [
                 {
                   lfam = "Processor";
                   patch = Lit 0;
                   logical = Lit 1;
                   lkind = Qppm_ast.X;
                   bound_depth = 0;
                   lsel = None;
                 };
               ]);
      };
    ];
  let wrong_width =
    {
      parsed with
      body =
        map_statements
          (function
            | Extract (r, Some st) ->
                Extract (r, Some { st with edst = { st.edst with hi = Add (st.edst.hi, Lit 1) } })
            | s -> s)
          parsed.body;
    }
  in
  rejected "wrong weighted check workspace refused" (fun () ->
      if Sys_statevector.refusal wrong_width <> None then raise (Code_layout.Invalid "refused"));
  let calls_text =
    "code steane d=3\n\
     gadget joint():\n\
    \  measure X data[0] Z data[2] -> c[0]\n\
     program[q: 3, c: 1]:\n\
    \  for 0 <= i < 2:\n\
    \    joint()\n"
  in
  let calls_source = Qppm_parse.parse_file calls_text in
  let calls = Rules1.compile ~layout Code.steane calls_source in
  check "retained fixed-layout gadget compiles" (calls.refusals = [] && calls.unresolved = []);
  let calls_qec = Qec_text_input.parse (Qec_print.render calls.file) in
  check "retained calls keep the full physical width" (data_width calls_qec = Lit 39);
  let y_text =
    "code steane d=3\nprogram[q: 3, c: 1]:\n  prepare |Y+> -> anc[0]\n  measure Z data[2] Y anc[0] -> c[0]\n"
  in
  let y = Rules1.compile ~layout Code.steane (Qppm_parse.parse_file y_text) in
  let y_qec = Qec_text_input.parse (Qec_print.render y.file) in
  check "an encoded Y state beside both families keeps their width" (data_width y_qec = Lit 39);
  let packed_text =
    "code steane d=3\nprogram[q: 3, c: 1]:\n  measure Y data[0] Z data[1] X data[2] -> c[0]\n"
  in
  let packed_layout_text = "Memory lp2 d=2 wires=[0,2)\nProcessor fivequbit d=3 wires=[2,3)\n" in
  let packed =
    Rules1.compile
      ~layout:(Code_layout.parse ~declared:[] packed_layout_text)
      Code.steane (Qppm_parse.parse_file packed_text)
  in
  let packed_qec = Qec_text_input.parse (Qec_print.render packed.file) in
  check "packed parents are deduplicated with code-specific check widths"
    (List.exists
       (function Extract (Lit 3, Some s) -> fold (Sub (s.edst.hi, s.edst.lo)) = Lit 24 | _ -> false)
       (statements packed_qec.body));
  check "packed and non-CSS families keep their actual physical widths" (data_width packed_qec = Lit 11);
  let same =
    Rules1.compile
      ~layout:
        (Code_layout.parse ~declared:[] "Memory steane d=3 wires=[0,2)\nProcessor steane d=3 wires=[2,3)\n")
      Code.steane source
  in
  check "same-code named families are also disjoint" (data_width same.file = Lit 21);
  (* `reset-read` under a layout: the read qubit's block is of its own family's code.
     ppmc's H on q[2] (three quarters), `measure Z q[2] -> c[0]` and `when c[0]: [frame Z q[0];
     frame X q[2]]` is one transversal X readout of Processor[0], its reset to |0> and the guarded
     body: no surgery; the readout band is the family code's X representative (3 for Steane). *)
  let reset_text =
    let rot k a m =
      Printf.sprintf
        "  prepare |Y+> -> anc[%d]\n\
        \  measure %s data[2] Z anc[%d] -> m[%d]\n\
        \  measure X anc[%d] -> m[%d]\n\
        \  when m[%d]:\n\
        \    frame %s data[2]\n\
        \  when m[%d]:\n\
        \    frame %s data[2]\n"
        a k a m a (m + 1) m k (m + 1) k
    in
    "code steane d=3\nprogram[q: 3, c: 1]:\n" ^ rot "Z" 0 0 ^ rot "X" 1 2 ^ rot "Z" 2 4
    ^ "  measure Z data[2] -> c[0]\n  when c[0]:\n    frame Z data[0]\n    frame X data[2]\n"
  in
  let reset_layout =
    Code_layout.parse ~declared:[] "Memory surface d=3 wires=[0,2)\nProcessor steane d=3 wires=[2,3)\n"
  in
  let reset_source = Qppm_parse.parse_file reset_text in
  let with_reset f =
    Optional_passes.reset_read.cell := true;
    Fun.protect ~finally:(fun () -> Optional_passes.reset_read.cell := false) f
  in
  let plain = Rules1.compile ~layout:reset_layout Code.steane reset_source in
  check "reset pattern without the pass: surgeries"
    (List.exists (function MergeOp _ -> true | _ -> false) (statements plain.file.body));
  let reset = with_reset (fun () -> Rules1.compile ~layout:reset_layout Code.steane reset_source) in
  check "reset-read under a layout compiles" (reset.refusals = [] && reset.unresolved = []);
  let reset_stmts = statements reset.file.body in
  check "reset-read under a layout: no surgery is left"
    (not (List.exists (function MergeOp _ -> true | _ -> false) reset_stmts));
  check "reset-read under a layout: the X readout of the qubit's own family, at its code's width"
    (List.exists
       (function
         | MeasLogical (f, b) ->
             f.lfam = "Processor" && f.lkind = Qppm_ast.X && fold (Sub (b.hi, b.lo)) = Lit 3
         | _ -> false)
       reset_stmts);
  check "reset-read under a layout: the block is prepared again in |0>"
    (List.exists (function PrepState (PSZero, PLogical f) -> f.lfam = "Processor" | _ -> false) reset_stmts);
  ignore (Qec_families.admit (Qec_text_input.parse (Qec_print.render reset.file)));
  (* the pass chain has the rule too (`Lower_fuse.match_reset`), and prints R1's bytes *)
  let reset_chain =
    with_reset (fun () ->
        Qec_lowering.compile_with Qec_lowering.Chain ~layout:reset_layout Code.steane reset_source)
  in
  check "reset-read is the chain's"
    (with_reset (fun () -> Qec_lowering.lowering_of ~layout:(Some reset_layout)) = Qec_lowering.Chain);
  check "reset-read under a layout: the chain compiles"
    (reset_chain.refusals = [] && reset_chain.unresolved = []);
  check "reset-read under a layout: the chain prints R1's bytes"
    (String.equal (Qec_print.render reset_chain.file) (Qec_print.render reset.file))
