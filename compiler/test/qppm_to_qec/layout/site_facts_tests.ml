(* Facts of a gadget's formals at its call sites, and the call-site candidates of the opt-in `site-bounds`. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Layout_fixtures

let site_src text = parse_with_yoked ("params n, top, m\ncode surface d=3\n" ^ text)

let () =
  (* facts of a gadget's formals at its call sites: pair(1, 5) puts a in Hot and b in Cold at its only site, so
     each operand of the gadget places itself *)
  (let pair_src =
     clone_src ~gadgets:"gadget pair(a, b):\n  measure Z data[a] Z data[b] -> c[0]\n" "  pair(1, 5) @ id()\n"
   in
   let rp = Lower_passes.compile ~layout:clone_layout surface pair_src in
   check "site facts place each operand of a gadget over its formals (a in Hot, b in Cold)"
     (rp.Rules1.refusals = []
     &&
     let fams =
       List.concat_map
         (fun (g : Qec_ast.gadget) ->
           if g.gname = "pair" then
             List.map
               (fun (f : lfactor) -> f.lfam)
               (List.concat_map Qec_operand_families.factors (statements g.gbody))
           else [])
         rp.Rules1.file.gadgets
     in
     List.mem "Hot" fams && List.mem "Cold" fams));
  refused_with "a call whose wires straddle two families is still refused"
    "cannot establish a single code family" (fun () ->
      ignore
        (Lower_passes.compile ~layout:clone_layout surface (clone_src ~gadgets:g_pair "  span(2) @ id()\n")));
  (* the call-site candidates below are the opt-in `site-bounds` *)
  let cascade =
    "gadget cascade(count, cb, tb):\n  for 0 <= i < count:\n    measure Z data[cb+i] Z data[tb+i] -> c[0]\n"
  in
  let safe_default = clone_src ~gadgets:cascade "  cascade(2, 0, 4) @ id()\n" in
  Site_facts.compute clone_layout safe_default;
  check "without site-bounds no endpoint fact is proposed"
    (not (List.mem (Add (Var "cb", Var "count"), Lit 4) (Site_facts.facts_of "cascade")));
  Optional_passes.site_bounds.cell := true;
  let cascade_src body = clone_src ~gadgets:cascade body in
  let safe_cascade = cascade_src "  cascade(2, 0, 4) @ id()\n" in
  Site_facts.compute clone_layout safe_cascade;
  check "a trip-only formal proposes a base-plus-bound fact checked at its call site"
    (List.mem (Add (Var "cb", Var "count"), Lit 4) (Site_facts.facts_of "cascade"));
  let cascaded = Lower_passes.compile ~layout:clone_layout surface safe_cascade in
  let cascade_families =
    List.concat_map
      (fun (g : Qec_ast.gadget) ->
        if g.gname <> "cascade" then []
        else
          List.map
            (fun (f : lfactor) -> f.lfam)
            (List.concat_map Qec_operand_families.factors (statements g.gbody)))
      cascaded.Rules1.file.gadgets
  in
  check "bounded cross-bank loops retain each operand's actual family"
    (cascaded.Rules1.refusals = [] && cascaded.unresolved = []
    && drops_lost cascaded.drops = 0
    && List.sort_uniq compare cascade_families = [ "Cold"; "Hot" ]);
  refused_with "endpoint candidates do not admit a span one wire past its family"
    "cannot establish a single code family" (fun () ->
      ignore (Lower_passes.compile ~layout:clone_layout surface (cascade_src "  cascade(3, 2, 4) @ id()\n")));
  refused_with "endpoint candidates must hold at every incompatible reachable site"
    "cannot establish a single code family" (fun () ->
      ignore
        (Lower_passes.compile ~layout:clone_layout surface
           (cascade_src "  cascade(2, 0, 4) @ id()\n  cascade(2, 4, 0) @ id()\n")));
  (* ── a scaled formal whose actual is a minimum has its literal bound as a fact ── *)
  let width_src bound =
    {
      (Qppm_parse.parse_file
         ("params m\ncode surface d=3\n"
        ^ "gadget width(w):\n  for 0 <= i < w:\n    measure Z data[4 + 2·w - (i+1)] -> c[0]\n"
        ^ "program[q: 8, c: 1]:\n  width((if " ^ bound ^ " < m then " ^ bound ^ " else m)) @ id()\n"))
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  Site_facts.compute clone_layout (width_src "2");
  check "the minimum min(2, m) at the only call gives w + 1 <= 3"
    (List.mem (Add (Var "w", Lit 1), Lit 3) (Site_facts.facts_of "width"));
  let widened = Lower_passes.compile ~layout:clone_layout surface (width_src "2") in
  check "with it the wires 4 + 2w - (i+1) are placed in Cold"
    (widened.Rules1.refusals = []
    && List.sort_uniq compare
         (List.concat_map
            (fun (g : Qec_ast.gadget) ->
              if g.gname <> "width" then []
              else
                List.map
                  (fun (f : lfactor) -> f.lfam)
                  (List.concat_map Qec_operand_families.factors (statements g.gbody)))
            widened.Rules1.file.gadgets)
       = [ "Cold" ]);
  refused_with "min(3, m) admits w = 3, whose wire 9 is past Cold" "cannot establish a single code family"
    (fun () -> ignore (Lower_passes.compile ~layout:clone_layout surface (width_src "3")));
  (* ── a formal subtracted from a sum naming another has the order as a fact ── *)
  let tail_src d t =
    {
      (Qppm_parse.parse_file
         ("params m\ncode surface d=3\n"
        ^ "gadget tail(D, tr):\n  for 0 <= i < tr:\n    measure Z data[D + 4 - tr + i] -> c[0]\n"
        ^ "program[q: 8, c: 1]:\n  tail((if " ^ d ^ " < m then " ^ d ^ " else m), (if " ^ t ^ " < m then " ^ t
        ^ " else m)) @ id()\n"))
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  Site_facts.compute clone_layout (tail_src "3" "2");
  check "min(2, m) <= min(3, m) at the only call gives tr <= D"
    (List.mem (Var "tr", Var "D") (Site_facts.facts_of "tail"));
  let tailed = Lower_passes.compile ~layout:clone_layout surface (tail_src "3" "2") in
  check "with it the wires D + 4 - tr + i are placed in Cold"
    (tailed.Rules1.refusals = []
    && List.sort_uniq compare
         (List.concat_map
            (fun (g : Qec_ast.gadget) ->
              if g.gname <> "tail" then []
              else
                List.map
                  (fun (f : lfactor) -> f.lfam)
                  (List.concat_map Qec_operand_families.factors (statements g.gbody)))
            tailed.Rules1.file.gadgets)
       = [ "Cold" ]);
  Site_facts.compute clone_layout (tail_src "2" "3");
  check "min(3, m) <= min(2, m) fails at m = 3: no order fact"
    (not (List.mem (Var "tr", Var "D") (Site_facts.facts_of "tail")));
  refused_with "tr = 3 > D = 2 puts the wire 3 in Hot" "cannot establish a single code family" (fun () ->
      ignore (Lower_passes.compile ~layout:clone_layout surface (tail_src "2" "3")));
  (* ── a formal's least literal bound over its sites, and a quotient bounded by it ── *)
  let low_src =
    {
      (Qppm_parse.parse_file
         ("code surface d=3\n" ^ "gadget low(j):\n  measure Z data[13 - (3·j)/2] -> c[0]\n"
        ^ "program[q: 8, c: 1]:\n  for 4 <= j < 7:\n    low(j) @ id()\n"))
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  Site_facts.compute clone_layout low_src;
  check "the loop 4 <= j < 7 around the only call gives 4 <= j"
    (List.mem (Lit 4, Var "j") (Site_facts.facts_of "low"));
  let lowed = Lower_passes.compile ~layout:clone_layout surface low_src in
  check "with it and j + 1 <= 7, 3j/2 lies in [6, 9] and the wire 13 - 3j/2 in Cold"
    (lowed.Rules1.refusals = []
    && List.sort_uniq compare
         (List.concat_map
            (fun (g : Qec_ast.gadget) ->
              if g.gname <> "low" then []
              else
                List.map
                  (fun (f : lfactor) -> f.lfam)
                  (List.concat_map Qec_operand_families.factors (statements g.gbody)))
            lowed.Rules1.file.gadgets)
       = [ "Cold" ]);
  (* ── a guard the facts decide, and a callee's bound from its caller's proved range ── *)
  let guarded = of_gexpr (IfLt (Lit 0, Mul (Lit 3, Var "t"), Add (Lit 4, Var "t"), Lit 0)) in
  check "the guard 0 < 3t under 1 <= t <= 3 is decided: the wire 4 + t is placed in Cold"
    (Code_layout.with_facts
       [ (Lit 1, Var "t"); (Add (Var "t", Lit 1), Lit 4) ]
       (fun () ->
         match Code_layout.resolve clone_layout ~binders:[] guarded with
         | fam, _, _ -> fam = "Cold"
         | exception Code_layout.Invalid _ -> false));
  check "without 1 <= t it is not (t = 0 is in Hot)"
    (Code_layout.with_facts
       [ (Add (Var "t", Lit 1), Lit 4) ]
       (fun () ->
         match Code_layout.resolve clone_layout ~binders:[] guarded with
         | _ -> false
         | exception Code_layout.Invalid _ -> true));
  let ranged_src =
    {
      (Qppm_parse.parse_file
         ("code surface d=3\n" ^ "gadget inner(t):\n  measure Z data[if 0 < 3·t then 4 + t else 0] -> c[0]\n"
        ^ "gadget outer(j):\n  inner(j + 1) @ id()\n"
        ^ "program[q: 8, c: 1]:\n  for 0 <= j < 3:\n    outer(j) @ id()\n"))
      with
      Qppm_ast.codes_decl = yoked;
    }
  in
  Site_facts.compute clone_layout ranged_src;
  check "j + 1 at outer's site, j in outer's proved range [0, 3): 1 <= t for inner"
    (List.mem (Lit 1, Var "t") (Site_facts.facts_of "inner"));
  let ranged = Lower_passes.compile ~layout:clone_layout surface ranged_src in
  check "with it inner's guarded wire is placed in Cold"
    (ranged.Rules1.refusals = []
    && List.sort_uniq compare
         (List.concat_map
            (fun (g : Qec_ast.gadget) ->
              if g.gname <> "inner" then []
              else
                List.map
                  (fun (f : lfactor) -> f.lfam)
                  (List.concat_map Qec_operand_families.factors (statements g.gbody)))
            ranged.Rules1.file.gadgets)
       = [ "Cold" ]);
  let global_span = "gadget globalSpan(count):\n  for 0 <= i < count:\n    measure Z data[n+i] -> c[0]\n" in
  let global_src extra body = site_src (global_span ^ extra ^ "program[q: top, c: 1]:\n" ^ body) in
  let global_endpoint = (fold (Add (Add (Var "n", Sub (Var "count", Lit 1)), Lit 1)), Var "top") in
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
      let src = global_src "" "  globalSpan(2) @ id()\n" in
      Site_facts.compute facts_layout src;
      check "global bank base plus trip-only formal yields a proved endpoint fact"
        (List.mem global_endpoint (Site_facts.facts_of "globalSpan"));
      let lowered = Lower_passes.compile ~layout:facts_layout surface src in
      let families =
        List.concat_map
          (fun (g : Qec_ast.gadget) ->
            if g.gname <> "globalSpan" then []
            else
              List.map
                (fun (f : lfactor) -> f.lfam)
                (List.concat_map Qec_operand_families.factors (statements g.gbody)))
          lowered.Rules1.file.gadgets
      in
      check "a global bank span lowers without inventing a local base formal"
        (lowered.Rules1.refusals = [] && lowered.unresolved = []
        && drops_lost lowered.drops = 0
        && List.sort_uniq compare families = [ "Cold" ]);
      let invalid = global_src "" "  globalSpan(2) @ id()\n  globalSpan(3) @ id()\n" in
      Site_facts.compute facts_layout invalid;
      check "one unproved call removes the global endpoint candidate"
        (not (List.mem global_endpoint (Site_facts.facts_of "globalSpan")));
      refused_with "a global endpoint must hold at every call" "cannot establish a single code family"
        (fun () -> ignore (Lower_passes.compile ~layout:facts_layout surface invalid));
      List.iter
        (fun (extra, body) ->
          Site_facts.compute facts_layout (global_src extra body);
          check "standalone endpoint discovery refuses a caller-shadowed global"
            (not (List.mem global_endpoint (Site_facts.facts_of "globalSpan"))))
        [
          ("gadget outer(n):\n  globalSpan(2) @ id()\n", "  outer(0) @ id()\n");
          ("", "  for 0 <= n < 2:\n    globalSpan(2) @ id()\n");
        ]);
  Optional_passes.site_bounds.cell := false;
  check "no stale facts after the tests" (!Code_layout.facts = [] && !Code_layout.requires_source None = [])

(* The cases below exercise the call-site candidates of the opt-in `site-bounds`. *)
let () = Optional_passes.site_bounds.cell := true

(* Beverland's runway shape: a call-only chain `outer -> wrapper` reaches a bounded leaf over its base
   and also a recursive lookup whose changing arguments make the whole footprint unknown.  The bounded
   part still proposes the base's bound, proved at every site; a site past the bound proves nothing. *)
let () =
  let saved_requires = !Code_layout.requires_source
  and saved_site = !Code_layout.site_facts
  and saved_facts = !Code_layout.facts in
  Fun.protect ~finally:(fun () ->
      Code_layout.requires_source := saved_requires;
      Code_layout.site_facts := saved_site;
      Code_layout.facts := saved_facts)
  @@ fun () ->
  Code_layout.facts := [];
  Code_layout.requires_source :=
    Code_layout.requires_hook ~params:[ "base"; "top" ]
      ~formals_of:(fun _ -> [])
      ~bind:[]
      (Requires.of_qppm_text "spec program:\n  requires base + 1 <= top\n");
  let layout = Code_layout.parse ~declared:[] "Data surface d=3 wires=[0, top)\n" in
  let source body =
    Qppm_parse.parse_file
      ("params base, top\ncode surface d=3\n" ^ "gadget leaf(q):\n  measure Z data[q] -> c[0]\n"
     ^ "gadget lookup(a):\n  measure Z data[0] -> c[0]\n  lookup(a+1) @ id()\n"
     ^ "gadget wrapper(b, a):\n  leaf(b) @ id()\n  lookup(a) @ id()\n"
     ^ "gadget outer(b):\n  wrapper(b, 0) @ id()\n" ^ "program[q: top, c: 1]:\n" ^ body)
  in
  let good = source "  outer(base) @ id()\n" in
  let tb = Data_footprint.table good.Qppm_ast.gadgets in
  check "a recursive lookup leaves the wrappers' footprint unknown"
    (List.for_all
       (fun name ->
         match Data_footprint.footprint tb name with
         | Data_footprint.Unknown _ -> true
         | Data_footprint.Known _ -> false)
       [ "wrapper"; "outer" ]);
  check "the bounded part keeps the leaf's wire over the base"
    (List.exists
       (fun (t : Code_layout.term) -> t.Code_layout.tlo = Var "b")
       (Data_footprint.bounded_part tb "outer"));
  let has_bound name = List.mem (Add (Var "b", Lit 1), Var "top") (Site_facts.facts_of name) in
  Site_facts.compute layout good;
  check "the bounded part proposes the base bound, proved at the program's site" (has_bound "outer");
  check "the bound reaches the wrapper one round later" (has_bound "wrapper");
  Site_facts.compute layout (source "  outer(top) @ id()\n");
  check "a site past the bound proves no base bound" ((not (has_bound "outer")) && not (has_bound "wrapper"));
  print_endline
    "multi-code bounded parts: an unknown recursive lookup leaves the bounded leaf's base bound proposed and \
     proved; past-bound control"
