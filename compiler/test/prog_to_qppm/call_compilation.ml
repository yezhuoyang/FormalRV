open Formalrv_compile
open Gexpr
open Prog

let check name ok = if not ok then failwith ("call compilation: " ^ name)

let rejects name thunk =
  try
    ignore (thunk ());
    failwith ("call compilation accepted " ^ name)
  with Prog.Perr _ -> ()

let gadget name body : gadget_decl =
  { dname = name; dparams = []; dwidth = Lit 2; dcwidth = Lit 0; dbody = body }

let source gs body =
  {
    empty_prog_file with
    fgadgets = gs;
    fprograms = [ { pname = "program"; pqubits = Lit 2; precords = Lit 0; pbody = body } ];
  }

let find gs name = List.find (fun (g : gadget_decl) -> g.dname = name) gs

let () =
  let leaf = gadget "leaf" (CSeq (CX_ (Lit 0), CX_ (Lit 1))) in
  let outer = gadget "outer" (CCall ("leaf", [], map_id)) in
  let f = source [ leaf; outer ] (CCall ("!rev!outer", [], map_id)) in
  let result = Reversal.materialize f in
  check "transitive reverse definitions"
    (List.map (fun g -> g.dname) result.fgadgets = [ "leaf"; "outer"; "!rev!leaf"; "!rev!outer" ]);
  check "reverse source sequence before lowering"
    ((find result.fgadgets "!rev!leaf").dbody = CSeq (CX_ (Lit 1), CX_ (Lit 0)));
  check "nested reverse citation" ((find result.fgadgets "!rev!outer").dbody = CCall ("!rev!leaf", [], map_id));
  check "reverse twice flips the citation"
    (Reversal.reverse_circ (CCall ("!rev!leaf", [], map_id)) = CCall ("leaf", [], map_id));
  check "no unsolicited inverse definitions"
    ((Reversal.materialize (source [ leaf; outer ] CSkip)).fgadgets = [ leaf; outer ]);
  let frame wire =
    Qppm_ast.FrameP [ { Qppm_ast.qubit = Lit wire; kind = Qppm_ast.X; reg = Qppm_ast.Q; sel = None } ]
  in
  check "compiled inverse is locally closed frames"
    (Passes.to_ppm (find result.fgadgets "!rev!leaf").dbody = Qppm_ast.App (frame 1, frame 0));
  rejects "unknown reverse" (fun () ->
      Reversal.materialize (source [ leaf ] (CCall ("!rev!missing", [], map_id))));
  let inverse_of body =
    (find
       (Reversal.materialize (source [ gadget "leaf" body ] (CCall ("!rev!leaf", [], map_id)))).fgadgets
       "!rev!leaf")
      .dbody
  in
  rejects "measurement inverse" (fun () -> inverse_of (CMeasure (Lit 0, Lit 0)));
  check "a rotation reverses between two flips"
    (inverse_of (CRz (Lit 0, Lit 2)) = CSeq (CX_ (Lit 0), CSeq (CRz (Lit 0, Lit 2), CX_ (Lit 0))));
  check "a gadget that calls itself has an inverse that calls itself"
    (inverse_of (CCall ("leaf", [], map_id)) = CCall ("!rev!leaf", [], map_id));
  rejects "reserved declaration name" (fun () ->
      Reversal.materialize (source [ { leaf with dname = "!rev!leaf" } ] CSkip));
  let shadow = CForRange ("i", Var "i", Lit 2, CX_ (Var "i")) in
  check "source substitution shadows bound formal but updates bound"
    (Circ_subst.subst_circ [ ("i", Lit 7) ] shadow = CForRange ("i", Lit 7, Lit 2, CX_ (Var "i")));
  let placed = CCall ("leaf", [ Var "i" ], MGen (Add (Var "i", Var idx_var))) in
  check "source substitution reaches nested call placement"
    (Circ_subst.subst_circ [ ("i", Lit 7); (idx_var, Lit 99) ] placed
    = CCall ("leaf", [ Lit 7 ], MGen (Add (Lit 7, Var idx_var))));
  let backwards = Sub (Sub (Add (Lit 0, Var "n"), Lit 1), Var "i") in
  check "loop reversal keeps symbolic structure and reverses placement"
    (Reversal.reverse_circ (CForRangeH ("i", Lit 0, Var "n", placed))
    = CForRange ("i", Lit 0, Var "n", CCall ("!rev!leaf", [ backwards ], MGen (Add (backwards, Var idx_var))))
    );
  check "descending loop reverses to ascending"
    (Reversal.reverse_circ (CForRangeDown ("i", Var "n", CX_ (Var "i")))
    = CForRange ("i", Lit 0, Var "n", CX_ (Var "i")));
  let forward_count = { Ppmc.zero_counts with frame = Lit 1 } in
  let reverse_count = { Ppmc.zero_counts with frame = Lit 7 } in
  let counted =
    Ppmc.counts_with
      [ ("leaf", ([], forward_count)); ("!rev!leaf", ([], reverse_count)) ]
      (Qppm_ast.Call ("!rev!leaf", [], Qppm_ast.MapId))
  in
  check "resource lookup selects materialized reverse definition" (counted.frame = Lit 7);
  let gs =
    List.map
      (fun g -> { Progc.qname = g.dname; qparams = g.dparams; qbody = Passes.to_ppm g.dbody })
      result.fgadgets
  in
  let text =
    Progc.assemble result
      [ "spec leaf:"; "  assumes {{ forward_input }}"; "  ensures {{ forward_output }}" ]
      gs
      (Passes.to_ppm (List.hd result.fprograms).pbody)
      (Lit 2) (Lit 0) "program"
  in
  let blocks = Prog.spec_blocks (Prog.split_on "\n" text) in
  let reverse_spec = List.assoc "!rev!leaf" blocks in
  check "inverse does not inherit the forward state assertion"
    (not (List.exists (fun l -> Prog.starts_with "assumes" (Prog.trim l)) reverse_spec));
  print_endline "call compilation regressions passed"
