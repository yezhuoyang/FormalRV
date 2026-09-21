open Formalrv_compile
open Gexpr
open Prog

let check name ok = if not ok then failwith ("call compilation: " ^ name)
let rejects name thunk =
  try ignore (thunk ()); failwith ("call compilation accepted " ^ name)
  with Prog.Perr _ -> ()

let gadget name body : gadget_decl =
  {dname = name; dparams = []; dwidth = GLit 2; dcwidth = GLit 0; dbody = body}

let source gs body =
  {empty_prog_file with fgadgets = gs;
    fprograms = [{pname = "program"; pqubits = GLit 2; precords = GLit 0; pbody = body}]}

let find gs name = List.find (fun (g : gadget_decl) -> g.dname = name) gs

let () =
  let leaf = gadget "leaf" (CSeq (CX_ (GLit 0), CX_ (GLit 1))) in
  let outer = gadget "outer" (CCall ("leaf", [], map_id)) in
  let f = source [leaf; outer] (CCall ("!rev!outer", [], map_id)) in
  let result = Progc.materialize_reverses f in
  check "transitive reverse definitions"
    (List.map (fun g -> g.dname) result.fgadgets =
      ["leaf"; "outer"; "!rev!leaf"; "!rev!outer"]);
  check "reverse source sequence before lowering"
    ((find result.fgadgets "!rev!leaf").dbody = CSeq (CX_ (GLit 1), CX_ (GLit 0)));
  check "nested reverse citation"
    ((find result.fgadgets "!rev!outer").dbody = CCall ("!rev!leaf", [], map_id));
  check "reverse twice flips the citation"
    (Progc.reverse_circ (CCall ("!rev!leaf", [], map_id)) = CCall ("leaf", [], map_id));
  check "no unsolicited inverse definitions"
    ((Progc.materialize_reverses (source [leaf; outer] CSkip)).fgadgets = [leaf; outer]);
  let frame wire = Qppm_ast.FrameP
    [{Qppm_ast.qubit = GLit wire; kind = Qppm_ast.X; reg = Qppm_ast.Q}] in
  check "compiled inverse is locally closed frames"
    (Ppmc.to_ppm (find result.fgadgets "!rev!leaf").dbody =
      Qppm_ast.App (frame 1, frame 0));
  rejects "unknown reverse" (fun () ->
    Progc.materialize_reverses (source [leaf] (CCall ("!rev!missing", [], map_id))));
  List.iter (fun (name, body) -> rejects name (fun () ->
    Progc.materialize_reverses
      (source [gadget "leaf" body] (CCall ("!rev!leaf", [], map_id)))))
    ["phase inverse", CRz (GLit 0, GLit 2);
     "measurement inverse", CMeasure (GLit 0, GLit 0);
     "recursive inverse", CCall ("leaf", [], map_id)];
  rejects "reserved declaration name" (fun () ->
    Progc.materialize_reverses (source [{leaf with dname = "!rev!leaf"}] CSkip));
  let shadow = CForRange ("i", GVar "i", GLit 2, CX_ (GVar "i")) in
  check "source substitution shadows bound formal but updates bound"
    (Progc.subst_circ ["i", GLit 7] shadow =
      CForRange ("i", GLit 7, GLit 2, CX_ (GVar "i")));
  let placed = CCall ("leaf", [GVar "i"], MGen (GAdd (GVar "i", GVar idx_var))) in
  check "source substitution reaches nested call placement"
    (Progc.subst_circ ["i", GLit 7; idx_var, GLit 99] placed =
      CCall ("leaf", [GLit 7], MGen (GAdd (GLit 7, GVar idx_var))));
  let backwards = GSub (GSub (GAdd (GLit 0, GVar "n"), GLit 1), GVar "i") in
  check "loop reversal keeps symbolic structure and reverses placement"
    (Progc.reverse_circ (CForRangeH ("i", GLit 0, GVar "n", placed)) =
      CForRange ("i", GLit 0, GVar "n",
        CCall ("!rev!leaf", [backwards], MGen (GAdd (backwards, GVar idx_var)))));
  check "descending loop reverses to ascending"
    (Progc.reverse_circ (CForRangeDown ("i", GVar "n", CX_ (GVar "i"))) =
      CForRange ("i", GLit 0, GVar "n", CX_ (GVar "i")));
  let forward_count = {Ppmc.zero_counts with frame = GLit 1} in
  let reverse_count = {Ppmc.zero_counts with frame = GLit 7} in
  let counted = Ppmc.counts_with ["leaf", ([], forward_count); "!rev!leaf", ([], reverse_count)]
    (Qppm_ast.Call ("!rev!leaf", [], Qppm_ast.MapId)) in
  check "resource lookup selects materialized reverse definition" (counted.frame = GLit 7);
  let gs = List.map (fun g ->
    {Progc.qname = g.dname; qparams = g.dparams; qbody = Ppmc.to_ppm g.dbody}) result.fgadgets in
  let text = Progc.assemble result
    ["spec leaf:"; "  assumes {{ forward_input }}"; "  ensures {{ forward_output }}"]
    gs (Ppmc.to_ppm (List.hd result.fprograms).pbody) (GLit 2) (GLit 0) "program" in
  let blocks = Prog.spec_blocks (Prog.split_on "\n" text) in
  let reverse_spec = List.assoc "!rev!leaf" blocks in
  check "inverse does not inherit the forward state assertion"
    (not (List.exists (fun l -> Prog.starts_with "assumes" (Prog.trim l)) reverse_spec));
  print_endline "call compilation regressions passed"
