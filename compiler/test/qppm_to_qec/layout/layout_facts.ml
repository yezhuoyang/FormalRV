(* What decides a wire's family: the `requires` conjuncts, the bounds of loops and the arms of `if`. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Layout_fixtures

let () =
  let compile_facts body = Lower_passes.compile ~layout:facts_layout surface (facts_src body) in
  let and_ = " \xe2\x88\xa7 " in
  refused_with "a symbolic wire's family needs a fact: none stated" "cannot establish a single code family"
    (fun () -> ignore (compile_facts "  g()\n"));
  with_requires "spec g:\n  requires n + 2 <= top\n" (fun () ->
      let r = compile_facts "  g()\n" in
      check "a gadget's own requires decides its wire's family"
        (r.Rules1.refusals = [] && r.unresolved = []
        && List.exists
             (fun (g : Qec_ast.gadget) ->
               g.gname = "g"
               && List.exists
                    (fun (f : lfactor) -> f.lfam = "Cold")
                    (List.concat_map Qec_operand_families.factors (statements g.gbody)))
             r.Rules1.file.gadgets));
  with_requires "spec g:\n  requires n + 1 <= top\n" (fun () ->
      refused_with "a requires that does not imply membership still refuses"
        "cannot establish a single code family" (fun () -> ignore (compile_facts "  g()\n")));
  (* facts combine, with multiplicity: n + 2 <= a and 2a + 1 <= top give n + 2 <= top *)
  with_requires
    ("spec g:\n  requires n + 2 <= a" ^ and_ ^ "2 * a + 1 <= top\n")
    (fun () -> check "facts combine with multiplicity" ((compile_facts "  g()\n").Rules1.refusals = []));
  (* one fact short of a chain still refuses: nothing links b to top *)
  with_requires
    ("spec g:\n  requires n + 2 <= a" ^ and_ ^ "a <= b\n")
    (fun () ->
      refused_with "an incomplete chain still refuses" "cannot establish a single code family" (fun () ->
          ignore (compile_facts "  g()\n")));
  with_requires
    ("spec g:\n  requires n + 2 <= a" ^ and_ ^ "a <= b" ^ and_ ^ "b + 0 <= top\n")
    (fun () -> check "chained facts decide the family" ((compile_facts "  g()\n").Rules1.refusals = []));
  (* a fact of the PROGRAM decides a shifted call's family *)
  refused_with "a shifted call's family needs a fact: none stated" "not provably inside one code family"
    (fun () -> ignore (compile_facts "  one() @ shift(n + 1)\n"));
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
      let src = facts_src "  one() @ shift(n + 1)\n" in
      let placed = Data_footprint.assign facts_layout src.gadgets src.prog_body in
      check "the program's requires places a shifted call's callee in Cold"
        (match placed "one" with Data_footprint.Placed f -> f.Code_layout.name = "Cold" | _ -> false));
  with_requires "spec program:\n  requires n + 1 <= top\n" (fun () ->
      refused_with "a program requires that does not imply membership still refuses"
        "not provably inside one code family" (fun () -> ignore (compile_facts "  one() @ shift(n + 1)\n")));
  (* the loop bound's name in the fact: the binder b < m is eliminated as b = t, t + 1 = m *)
  with_requires "spec lp:\n  requires n + m + 1 <= top\n" (fun () ->
      check "a loop-bounded wire is decided under a fact over the bound"
        ((compile_facts "  lp()\n").Rules1.refusals = []));
  with_requires "spec lp:\n  requires n + m <= top\n" (fun () ->
      refused_with "a fact one short of the loop's last wire still refuses"
        "cannot establish a single code family" (fun () -> ignore (compile_facts "  lp()\n")));
  (* Global-only conjuncts of the program's requires reach every gadget *)
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
      let r = compile_facts "  g()\n" in
      check "a global-only program fact decides a gadget's wire (the gadget has no requires)"
        (r.Rules1.refusals = []
        && List.exists
             (fun (g : Qec_ast.gadget) ->
               g.gname = "g"
               && List.exists
                    (fun (f : lfactor) -> f.lfam = "Cold")
                    (List.concat_map Qec_operand_families.factors (statements g.gbody)))
             r.Rules1.file.gadgets));
  with_requires "spec program:\n  requires n + m + 1 <= top\n" (fun () ->
      check "a global-only program fact decides a loop-bounded gadget wire"
        ((compile_facts "  lp()\n").Rules1.refusals = []);
      refused_with "a program fact naming a gadget formal (shadowing the global m) is not exported"
        "cannot establish a single code family" (fun () -> ignore (compile_facts "  k(0)\n")));
  with_requires "spec program:\n  requires n + a + 1 <= top\n" (fun () ->
      refused_with "a program fact naming a local (not a parameter) is not exported"
        "cannot establish a single code family" (fun () -> ignore (compile_facts "  h(0)\n")))

let () =
  (* ── path-sensitive bounds.  A loop bound with a conditional (`min`) is proved by
     cases on its condition, each case adding the branch condition as a fact. ── *)
  let path_layout =
    Code_layout.parse ~declared:yoked
      "Hot surface d=3 wires=[0, 8)\n\
       Cold YokedSurface2D_d3_w4 d=12 wires=[8, 20)\n\
       Hot2 surface d=3 wires=[20, 43)\n"
  in
  let path_src body =
    {
      (Qppm_parse.parse_file ("code surface d=3\ngadget gl():\n" ^ body ^ "program[q: 43, c: 1]:\n  gl()\n")) with
      Qppm_ast.codes_decl = yoked;
    }
  in
  let path_factors body =
    let r = Lower_passes.compile ~layout:path_layout surface (path_src body) in
    check "a path-sensitive loop lowers without drops"
      (r.Rules1.refusals = [] && r.unresolved = [] && drops_lost r.drops = 0);
    List.concat_map
      (fun (g : Qec_ast.gadget) ->
        List.map
          (fun (f : lfactor) -> f.lfam)
          (List.concat_map Qec_operand_families.factors (statements g.gbody)))
      r.Rules1.file.gadgets
  in
  (* wire 40 + i, i < min(3, 12 - 3j), j < 4: the largest i is 2 (j <= 3), so 42 < 43 *)
  let min_loop wire =
    "  for 0 <= j < 4:\n    for 0 <= i < (if 3 < 12-j*3 then 3 else 12-j*3):\n      measure Z data[" ^ wire
    ^ "] -> c[0]\n"
  in
  check "a min-bounded loop's wire is placed in Hot2 by cases on the min"
    (List.mem "Hot2" (path_factors (min_loop "40+i")));
  refused_with "one wire further the min-bounded loop leaves Hot2" "crosses a family boundary" (fun () ->
      ignore (Lower_passes.compile ~layout:path_layout surface (path_src (min_loop "41+i"))));
  (* correlated binders: 8 + 3j + i < 8 + 12 only because i < min(3, 12 - 3j) *)
  check "correlated binders: the cold wires 8 + 3j + i stay in Cold"
    (List.mem "Cold" (path_factors (min_loop "8+3*j+i")));
  refused_with "the same correlated wires one higher leave Cold" "crosses a family boundary" (fun () ->
      ignore (Lower_passes.compile ~layout:path_layout surface (path_src (min_loop "9+3*j+i"))));
  (* ── an arm of `if` runs only where its condition holds (Lower_select.narrow) ── *)
  let arm cond wire =
    "  for 0 <= i < 4:\n    if " ^ cond ^ ":\n      measure Z data[" ^ wire ^ "] -> c[0]\n"
  in
  check "under `i != 0` the wire 20 - i stays in Cold (20 at i = 0 is Hot2's)"
    (List.mem "Cold" (path_factors (arm "i != 0" "20-i")));
  check "under `3 - (i+1) != 0` the wire 17 + i stays in Cold (20 at i = 3 is Hot2's)"
    (List.mem "Cold" (path_factors (arm "3-(i+1) != 0" "17+i")));
  refused_with "`i != 0` bounds i from below only: 17 + i still reaches Hot2" "crosses a family boundary"
    (fun () -> ignore (Lower_passes.compile ~layout:path_layout surface (path_src (arm "i != 0" "17+i"))))

let () =
  let compile_facts body = Lower_passes.compile ~layout:facts_layout surface (facts_src body) in
  (* ── a bound the program's requires states, not the naturals *)
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
      check "a program fact still decides a wire (control)" ((compile_facts "  g()\n").Rules1.refusals = []));
  (* ── requires_hook survives a conjunct that overflows the naturals once bound ── *)
  let hook_specs =
    Requires.of_qppm_text "spec g:\n  requires n + 2 <= top \xe2\x88\xa7 1 < 2^e \xe2\x88\xa7 n + w <= top\n"
  in
  let hooked =
    Code_layout.requires_hook
      ~gadget_bind:(function "g" -> [ ("w", Lit 3) ] | _ -> [])
      ~params:[ "n"; "top"; "e"; "w" ]
      ~formals_of:(function "g" -> [ "w" ] | _ -> [])
      ~bind:[ ("e", Lit 1100) ]
      hook_specs (Some "g")
  in
  check "an overflowing conjunct (2^1100) is dropped, the others kept"
    (List.map Requires.clause_text hooked = [ "n + 2 \xe2\x89\xa4 top"; "n + 3 \xe2\x89\xa4 top" ]);
  (* ── a gadget over its own formals is placed by its unshifted call sites ── *)
  let site_src text =
    {
      (Qppm_parse.parse_file ("params n, top, m\ncode surface d=3\n" ^ text)) with
      Qppm_ast.codes_decl = yoked;
    }
  in
  let site_assign text =
    let src = site_src text in
    Data_footprint.assign facts_layout src.gadgets src.prog_body
  in
  with_requires "spec program:\n  requires n + 2 <= top\n" (fun () ->
      let placed_cold name p =
        match p name with Data_footprint.Placed f -> f.Code_layout.name = "Cold" | _ -> false
      in
      let by_site =
        site_assign "gadget h(a):\n  measure Z data[a] -> c[0]\nprogram[q: top, c: 1]:\n  h(n + 1) @ id()\n"
      in
      check "a gadget whose wire is its formal is placed by its one unshifted call site"
        (placed_cold "h" by_site);
      let two_sites =
        site_assign
          "gadget h(a):\n\
          \  measure Z data[a] -> c[0]\n\
           program[q: top, c: 1]:\n\
          \  h(n + 1) @ id()\n\
          \  h(0) @ id()\n"
      in
      check "two unshifted sites in two families leave it Global (the operand refusal stays)"
        (two_sites "h" = Data_footprint.Global);
      let absolute =
        site_assign "gadget h():\n  measure Z data[n + 1] -> c[0]\nprogram[q: top, c: 1]:\n  h() @ id()\n"
      in
      check "a gadget that places its own wires stays Global" (absolute "h" = Data_footprint.Global);
      let dead =
        site_assign
          "gadget h(a):\n\
          \  measure Z data[a] -> c[0]\n\
           gadget dead():\n\
          \  h(0) @ id()\n\
           program[q: top, c: 1]:\n\
          \  h(n + 1) @ id()\n"
      in
      check "a call in a gadget nothing reaches does not constrain the placement" (placed_cold "h" dead))
