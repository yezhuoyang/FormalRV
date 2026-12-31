(* Layouts in the pass chain (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3): symbolic family ranges, family-monomorphic
   shifted calls, and the obligations carried as `requires` conjuncts. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Qec_shift
open Layout_fixtures

let () =
  check "a layout is routed through the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some layout) = Qec_lowering.Chain)

let () =
  (* A symbolic-width program over two families: Hot, surface d=3, and Cold, the P1 yoked
     fixture (k = 2).  `touch` is called at every Cold wire and calls `inner` at its own
     base, so both are placed in Cold; `hot` is placed in Hot. *)
  let sym_text =
    "params expBase, top\n\
     code surface d=3\n\
     gadget inner():\n\
    \  measure Z data[0] -> c[0]\n\
    \  when c[0]:\n\
    \    frame X data[0]\n\
     gadget touch():\n\
    \  inner() @ shift(0)\n\
    \  measure X data[0] -> c[0]\n\
     gadget hot():\n\
    \  measure Z data[0] -> c[0]\n\
     program[q: top, c: 1]:\n\
    \  for 0 <= i < expBase:\n\
    \    hot() @ shift(i)\n\
    \  for expBase <= w < top:\n\
    \    touch() @ shift(w)\n"
  in
  let sym_layout_text =
    "Hot surface d=3 wires=[0, expBase)\nCold YokedSurface2D_d3_w4 d=12 wires=[expBase, top)\n"
  in
  let sym_src = { (Qppm_parse.parse_file sym_text) with Qppm_ast.codes_decl = yoked } in
  let sym_layout = Code_layout.parse ~declared:yoked sym_layout_text in
  check "symbolic endpoints parse"
    (List.map (fun (f : Code_layout.family) -> (f.lo, f.hi)) sym_layout
    = [ (Lit 0, Var "expBase"); (Var "expBase", Var "top") ]);
  check "a symbolic layout is routed through the pass chain"
    (Qec_lowering.lowering_of ~layout:(Some sym_layout) = Qec_lowering.Chain);
  let placements = Data_footprint.assign sym_layout sym_src.gadgets sym_src.prog_body in
  let placed_in name family =
    match placements name with Data_footprint.Placed f -> f.Code_layout.name = family | _ -> false
  in
  check "touch and the gadget it calls at its own base are placed in Cold"
    (placed_in "touch" "Cold" && placed_in "inner" "Cold");
  check "hot is placed in Hot" (placed_in "hot" "Hot");
  check "the footprint of touch is its one local wire, through inner"
    (match Data_footprint.footprint (Data_footprint.table sym_src.gadgets) "touch" with
    | Data_footprint.Known [ t ] -> t.Code_layout.tlo = Lit 0 && t.thi = Lit 0
    | _ -> false);
  let sym = Lower_passes.compile ~layout:sym_layout surface sym_src in
  check "the symbolic layout compiles without drops"
    (sym.refusals = [] && drops_lost sym.drops = 0 && sym.unresolved = []);
  let sym_out = Qec_print.render sym.file in
  let sym_qec = Qec_text_input.parse sym_out in
  check "symbolic QEC text round trip" (Qec_print.render sym_qec = sym_out);
  let sfs = Qec_families.admit ~allow_default:false sym_qec in
  check "Hot holds expBase blocks" (Code_layout.same (Qec_families.find sfs "Hot").count (Var "expBase"));
  check "Cold holds (top - expBase + 1)/2 blocks (k = 2)"
    (Code_layout.same (Qec_families.find sfs "Cold").count
       (Div (Add (Sub (Var "top", Var "expBase"), Lit 1), Lit 2)));
  let gadget name = List.find (fun g -> g.gname = name) sym_qec.gadgets in
  let factors_of name = List.concat_map Qec_operand_families.factors (statements (gadget name).gbody) in
  let local = Sub (Var data_base_formal, Var "expBase") in
  check "a placed gadget maps its wires by Cold from its data base and Cold's global LO"
    (List.exists
       (fun (f : lfactor) ->
         f.lfam = "Cold"
         && Code_layout.same f.patch (Div (local, Lit 2))
         && Code_layout.same f.logical (Mod (local, Lit 2)))
       (factors_of "touch" @ factors_of "inner"));
  check "a gadget placed in Hot maps by Hot (k = 1)"
    (List.exists
       (fun (f : lfactor) ->
         f.lfam = "Hot" && Code_layout.same f.patch (Sub (Var data_base_formal, Lit 0)) && f.logical = Lit 0)
       (factors_of "hot"));
  check "the call passes the Cold wire as the callee's data base"
    (List.exists (fun (name, args) -> name = "touch" && List.hd args = Var "w") (calls sym_qec.body));
  check "the gadget keeps the global family binding"
    (List.exists
       (function
         | FFam (_, count, "Cold") -> Code_layout.same count (Qec_families.find sfs "Cold").count | _ -> false)
       (gadget "touch").gformals);
  check "an unprovable nonempty range is an obligation, not a refusal"
    (List.mem "layout: family Hot is nonempty: 0 < expBase" !Code_layout.obligations);
  (* ── unproved layout obligations as executable `requires` conjuncts ── *)
  let has_clause (g : gadget) text = List.exists (fun c -> Requires.clause_text c = text) g.grequires in
  check "the nonempty obligations are carried as `requires` conjuncts of every gadget"
    (sym_qec.gadgets <> []
    && List.for_all (fun g -> has_clause g "0 < expBase" && has_clause g "expBase < top") sym_qec.gadgets);
  check "a placed gadget's block index, proved at its call sites, is not carried"
    (List.for_all
       (fun g -> List.for_all (fun c -> not (contains (Requires.clause_text c) data_base_formal)) g.grequires)
       sym_qec.gadgets);
  let body_text =
    "params expBase, top\n\
     code surface d=3\n\
     gadget g():\n\
    \  measure Z data[0] -> c[0]\n\
     program[q: top, c: 1]:\n\
    \  for expBase <= w < top:\n\
    \    measure Z data[w] -> c[0]\n\
    \  for 0 <= v < expBase:\n\
    \    g() @ shift(v)\n"
  in
  let body_r =
    Lower_passes.compile ~layout:sym_layout surface
      { (Qppm_parse.parse_file body_text) with Qppm_ast.codes_decl = yoked }
  in
  let body_out = Qec_print.render body_r.Rules1.file in
  let body_qec = Qec_text_input.parse body_out in
  check "a carried `requires` reprints byte for byte" (Qec_print.render body_qec = body_out);
  let quantified =
    "(\xe2\x88\x80 w < top . expBase \xe2\x89\xa4 w \xe2\x86\x92 (w - expBase)/2 < (top - expBase + 1)/2)"
  in
  Printf.printf "program-body block-index obligation carried as: requires %s\n"
    (Requires.to_string (List.hd body_qec.gadgets).grequires);
  check "a program-body block index is carried, quantified over its loop binder"
    (has_clause (List.hd body_qec.gadgets) quantified);
  check "the staged compiler's fact reader keeps the quantified conjunct"
    (List.length (Conditional_facts.quantified_of (List.hd body_qec.gadgets).grequires) = 1);
  let lone =
    Lower_passes.compile ~layout:sym_layout surface
      {
        (Qppm_parse.parse_file
           "params expBase, top\n\
            code surface d=3\n\
            program[q: top, c: 1]:\n\
           \  for expBase <= w < top:\n\
           \    measure Z data[w] -> c[0]\n")
        with
        Qppm_ast.codes_decl = yoked;
      }
  in
  let lone_c = Qec_families.carry_obligations lone.Rules1.file in
  check "a file with no gadget has nowhere to carry the program's obligations: they are returned as lost"
    (lone_c.Qec_families.placed = [] && List.length lone_c.Qec_families.lost = 3)

let () =
  (* Refusals of symbolic layouts and placed calls. *)
  let program body width =
    {
      (Qppm_parse.parse_file
         ("params top\n\
           code surface d=3\n\
           gadget pair():\n\
          \  measure Z data[0] Z data[1] -> c[0]\n\
           gadget single():\n\
          \  measure Z data[0] -> c[0]\n\
           program[q: " ^ width ^ ", c: 1]:\n" ^ body))
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  let two =
    Code_layout.parse ~declared:yoked
      "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, top + 8)\n"
  in
  refused_with "a call whose footprint straddles two families" "straddles two code families" (fun () ->
      ignore (Lower_passes.compile ~layout:two surface (program "  pair() @ shift(3)\n" "top + 8")));
  (* A gadget that two families need is not refused ("would be compiled for two code
     families"); it is now cloned, one copy per family (Clone_by_family), and lowers *)
  (let r =
     Lower_passes.compile ~layout:two surface
       (program "  single() @ shift(1)\n  single() @ shift(5)\n" "top + 8")
   in
   check "a gadget placed in two families is cloned and lowers"
     (r.Rules1.refusals = [] && r.unresolved = []
     && List.exists (fun (g : Qec_ast.gadget) -> g.gname = "single__Hot") r.Rules1.file.gadgets
     && List.exists (fun (g : Qec_ast.gadget) -> g.gname = "single__Cold") r.Rules1.file.gadgets));
  refused_with "a call outside every family" "not provably inside one code family" (fun () ->
      ignore (Lower_passes.compile ~layout:two surface (program "  single() @ shift(top + 8)\n" "top + 8")));
  refused_with "a symbolic width that is not the last HI" "program logical width must equal" (fun () ->
      ignore (Lower_passes.compile ~layout:two surface (program "  single() @ shift(5)\n" "top + 7")));
  refused_with "an endpoint naming no program parameter" "not a declared program parameter" (fun () ->
      ignore
        (Lower_passes.compile
           ~layout:
             (Code_layout.parse ~declared:yoked
                "Hot surface d=3 wires=[0, 4)\nCold YokedSurface2D_d3_w4 d=12 wires=[4, top + 8 + n)\n")
           surface
           (program "  single() @ shift(5)\n" "top + 8")));
  refused_with "symbolic ranges must be contiguous" "contiguous" (fun () ->
      ignore
        (Code_layout.parse ~declared:yoked
           "Hot surface d=3 wires=[0, top)\nCold YokedSurface2D_d3_w4 d=12 wires=[top + 1, top + 8)\n"));
  refused_with "R1 still refuses shifted calls under a layout" "shifted calls need specialization" (fun () ->
      ignore (Rules1.compile ~layout:two surface (program "  single() @ shift(5)\n" "top + 8")))
