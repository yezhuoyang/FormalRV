(* `rank-copies` (.qppm -> .qppm): a recursion with a rank that is a number becomes a gadget per level.

   The program: a binary tree of depth 2, a small unary-iteration lookup.  A node joins a fresh ancilla
   with its control and an address bit, runs its first child, toggles, runs its second child; a leaf
   writes a word through its control.
   `shape-copies` is checked on a small call chain below.
   Checked:
   - the pass: one copy per rank, no self call left, a literal branch taken, the rank's value and a
     passed-through formal substituted, calls from outside sent to the copy of their rank, and a
     program with no recursion unchanged; each copy's numbers recorded for its `requires`;
   - summaries: a guarded newest writer shadows its literal slot only with `rank-copies`, and a tree
     whose nodes write literal slots under guards lowers to the same bytes either way (chain and R1);
   - the schedule: the same program as a recursion takes longer than as copies with `call-windows`,
     which overlap a node with its children. *)
open Formalrv_compile
open Qppm_ast

let test = "rank copies"
let check label ok = if not ok then Pipeline_fixture.fail test label

let src =
  String.concat "\n"
    [
      "code surface d=3";
      "gadget tree(d, w, ctrl, addr, anc0):";
      "  if d != 0:";
      "    prepare |Y+> -> anc[0]";
      "    measure Z q[ctrl] Z anc[0] -> m[0]";
      "    measure Z q[addr+d-1] X anc[0] -> m[1]";
      "    measure X anc[0] -> m[2]";
      "    tree(d-1, w, anc0+d-1, addr, anc0) @ id()";
      "    prepare |Y+> -> anc[1]";
      "    measure Z q[ctrl] Z anc[1] -> m[3]";
      "    measure X anc[1] -> m[4]";
      "    tree(d-1, w, anc0+d-1, addr, anc0) @ id()";
      "  else:";
      "    prepare |Y+> -> anc[0]";
      "    measure Z q[ctrl] X q[w] Z anc[0] -> m[0]";
      "    measure X anc[0] -> m[1]";
      "";
      "program[q: 7, c: 64]:";
      "  tree(2, 6, 0, 1, 3) @ id()";
      "";
    ]

let rec self_calls name = function
  | Call (nm, _, _) -> if nm = name then 1 else 0
  | App (a, b) | Ite (_, a, b) -> self_calls name a + self_calls name b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      self_calls name b
  | _ -> 0

let lower (f : qppm_file) : string =
  let surface = Code.resolve ~declared:[] "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain surface f in
  if not (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0) then
    Pipeline_fixture.fail test "the program lowers without drops";
  Pipeline_fixture.fresh_zero ~test
    (Qec_print.render (Qec_families.carry_obligations r.Rules1.file).Qec_families.file)

let () =
  let parsed = Qppm_parse.parse_file src in
  let copied, log = Rank_copies.apply parsed in
  List.iter print_endline log;
  let names = List.map (fun g -> g.gname) copied.gadgets in
  check "one copy per rank, the source gone" (names = [ "tree__r0"; "tree__r1"; "tree__r2" ]);
  check "no copy calls itself or the source"
    (List.for_all (fun g -> self_calls g.gname g.gbody = 0 && self_calls "tree" g.gbody = 0) copied.gadgets);
  let g r = List.find (fun g -> g.gname = r) copied.gadgets in
  check "a node calls the copy below it, twice"
    (self_calls "tree__r0" (g "tree__r1").gbody = 2 && self_calls "tree__r1" (g "tree__r2").gbody = 2);
  check "the leaf is the else branch: no call" (self_calls "tree__r0" (g "tree__r0").gbody = 0);
  check "the program calls the copy of its rank"
    (match copied.prog_body with Some b -> self_calls "tree__r2" b = 1 | None -> false);
  let plain =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "code surface d=3";
           "gadget g(x):";
           "  measure Z q[x] -> m[0]";
           "";
           "program[q: 1, c: 1]:";
           "  g(0) @ id()";
           "";
         ])
  in
  let same, l = Rank_copies.apply plain in
  check "no recursion: unchanged" (same == plain && l = []);
  (* a copy's `requires` states the numbers it was made for: the rank and the formals passed through at
     one value (`ctrl` differs per level and is not one number) *)
  let values = Option.value ~default:[] (List.assoc_opt "tree__r2" !Code_layout.clone_values) in
  check "each copy records its rank and its fixed formals"
    (List.mem ("d", 2) values
    && List.mem ("w", 6) values
    && List.mem ("anc0", 3) values
    && (not (List.mem_assoc "ctrl" values))
    && List.mem ("d", 0) (Option.value ~default:[] (List.assoc_opt "tree__r0" !Code_layout.clone_values)));
  (* Summaries: each node writes literal record slots under a guard, and every node calls the level
     below twice, so without shadowing by guarded writers a copy's summary doubles per level.  With
     `rank-copies` on, the newest writer of a literal slot shadows the older ones; the lowered program
     is the same either way, in the chain and in R1. *)
  let guarded_tree =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "code surface d=3";
           "gadget gtree(d, w, ctrl, addr, anc0):";
           "  if d != 0:";
           "    prepare |Y+> -> anc[0]";
           "    measure Z q[ctrl] Z anc[0] -> m[0]";
           "    measure X anc[0] -> m[1]";
           "    when m[0]:";
           "      prepare |Y+> -> anc[1]";
           "      measure Z q[addr+d-1] Z anc[1] -> m[2]";
           "      measure X anc[1] -> m[3]";
           "    gtree(d-1, w, anc0+d-1, addr, anc0) @ id()";
           "    gtree(d-1, w, anc0+d-1, addr, anc0) @ id()";
           "    when m[3]:";
           "      frame X q[ctrl]";
           "  else:";
           "    prepare |Y+> -> anc[0]";
           "    measure Z q[ctrl] X q[w] Z anc[0] -> m[0]";
           "    measure X anc[0] -> m[1]";
           "";
           "program[q: 9, c: 64]:";
           "  gtree(4, 8, 0, 1, 4) @ id()";
           "";
         ])
  in
  let guarded_copies, _ = Rank_copies.apply guarded_tree in
  let render lowering =
    let r = Qec_lowering.compile_with lowering (Code.resolve ~declared:[] "surface" 3) guarded_copies in
    check "the guarded tree lowers" (r.Rules1.refusals = []);
    Qec_print.render r.Rules1.file
  in
  let lowerings () = (render Qec_lowering.Chain, render (Qec_lowering.R1 "test")) in
  let cell = Optional_passes.rank_copies.cell in
  let saved = !cell in
  let export ?(maybe = false) n : Lower_ssa.export =
    {
      esrc = Gexpr.Lit n;
      esrc_reg = Qppm_ast.M;
      emaybe_written = maybe;
      eopaque = false;
      eunsupported_escape = None;
      ebnd = None;
      edef = Lower_ssa.Leaf n;
      eouter = [];
    }
  in
  let newest_first = [ export ~maybe:true 2; export 2; export ~maybe:true 2; export 3 ] in
  cell := false;
  let kept_off = List.length (Lower_resolve.compact_exports newest_first) in
  cell := true;
  let kept_on = List.length (Lower_resolve.compact_exports newest_first) in
  check "a guarded newest writer shadows its slot's older writers only with rank-copies"
    (kept_off = 3 && kept_on = 2);
  cell := false;
  let without = lowerings () in
  cell := true;
  let shadowed = lowerings () in
  cell := saved;
  check "guarded writers shadowing older ones change no lowered byte (chain)" (fst without = fst shadowed);
  check "guarded writers shadowing older ones change no lowered byte (R1)" (snd without = snd shadowed);
  (* `shape-copies`: a copy per value of a formal that reaches a loop bound; an address formal stays *)
  let looks =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "code surface d=3";
           "gadget inner(n, x):";
           "  for 0 <= j < n:";
           "    measure Z q[x+j] -> m[j]";
           "";
           "gadget look(w, x):";
           "  inner(w, x) @ id()";
           "";
           "gadget flat(x):";
           "  measure Z q[x] -> m[0]";
           "";
           "program[q: 9, c: 64]:";
           "  look(2, 0) @ id()";
           "  look(3, 3) @ id()";
           "  look(3, 6) @ id()";
           "  flat(0) @ id()";
           "";
         ])
  in
  let shaped, _ = Shape_copies.apply looks in
  let names = List.sort compare (List.map (fun g -> g.gname) shaped.gadgets) in
  check "a copy per value of the shaping formal, through the call; the address formal is not copied by"
    (names = [ "flat"; "inner__s2"; "inner__s3"; "look__s2"; "look__s3" ]);
  check "the two calls at w = 3 share a copy"
    (match shaped.prog_body with
    | Some b -> self_calls "look__s3" b = 2 && self_calls "look__s2" b = 1
    | None -> false);
  (* a copy's `requires` states its values: `n = 3`, and the source's clauses read 3 for n *)
  check "each copy records the values it was made for"
    (List.assoc_opt "inner__s3" !Code_layout.clone_values = Some [ ("n", 3) ]
    && List.assoc_opt "look__s2" !Code_layout.clone_values = Some [ ("w", 2) ]);
  let lowered =
    (Qec_lowering.compile_with (Qec_lowering.R1 "test") (Code.rotated_surface 3) shaped).Rules1.file
  in
  let spec_source =
    String.concat "\n"
      [ "gadget inner(n, x):"; ""; "spec inner:"; "  ∀α ."; "  requires 0 < n ∧ x + n ≤ 9"; "" ]
  in
  let carried, _ = Qec_requires.attach ~source:spec_source lowered in
  let req name =
    match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) carried.Qec_ast.gadgets with
    | Some g ->
        List.map
          (fun (c : Requires.clause) -> List.map Requires.atom_text c.Requires.disj)
          g.Qec_ast.grequires
    | None -> []
  in
  Printf.printf "inner__s3 requires: %s\n" (String.concat " ∧ " (List.concat (req "inner__s3")));
  check "the copy's requires carries n = 3 and the source's clauses at n = 3"
    (List.mem [ "n = 3" ] (req "inner__s3")
    && List.exists (fun c -> List.exists (fun t -> t = "x + 3 ≤ 9") c) (req "inner__s3"));
  (* a value whose body term leaves the native integers (2^n at n = 2048, Zhou2025's paper point) has no copy:
     the call keeps its gadget; another value of the same gadget is still copied *)
  let big =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "code surface d=3";
           "gadget wide(n, x):";
           "  for 0 <= j < n:";
           "    measure Z q[x+j] -> m[j]";
           "  sub(2^n, x) @ id()";
           "";
           "gadget sub(k, x):";
           "  measure Z q[x] -> m[0]";
           "";
           "gadget synthItemX(x):";
           "  measure Z q[x] -> m[0]";
           "";
           "program[q: 9, c: 4096]:";
           "  wide(2048, 0) @ id()";
           "  wide(2, 4) @ id()";
           "";
         ])
  in
  let wide, wlog = Shape_copies.apply big in
  let wnames = List.sort compare (List.map (fun g -> g.gname) wide.gadgets) in
  check "no copy at a value past the native integers; the small value is copied"
    (List.mem "wide" wnames && List.mem "wide__s2" wnames
    && (not (List.mem "wide__s2048" wnames))
    && List.exists (fun l -> String.length l >= 9 && String.sub l 0 9 = "wide: no ") wlog);
  check "a gadget the program never calls (a synthesis item the System compiler names) is kept"
    (List.mem "synthItemX" wnames);
  (* a conditional the index language cannot hold (`IfLt`, Gidney2025's paper point, which refused the whole
     prepare before): no copy either; with no copy made the file comes back as it was *)
  let cond =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "code surface d=3";
           "gadget inner(n, x):";
           "  for 0 <= j < n:";
           "    measure Z q[x+j] -> m[j]";
           "  inner2(if n < 3 then n else 3, x) @ id()";
           "";
           "gadget inner2(k, x):";
           "  measure Z q[x+k] -> m[0]";
           "";
           "program[q: 9, c: 64]:";
           "  inner(2, 0) @ id()";
           "";
         ])
  in
  let conds, _ = Shape_copies.apply cond in
  let cnames = List.map (fun g -> g.gname) conds.gadgets in
  check "a conditional in the body does not refuse the pass: no copy, the call keeps its gadget"
    (List.mem "inner" cnames && not (List.mem "inner__s2" cnames));
  let nop =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "code surface d=3";
           "gadget g(x):";
           "  measure Z q[x] -> m[0]";
           "";
           "program[q: 1, c: 1]:";
           "  g(0) @ id()";
           "";
         ])
  in
  let same, _ = Shape_copies.apply nop in
  check "no loop bound in a formal: unchanged" (same == nop);
  Parameter_point.point := Some [];
  let base =
    [ "derive-contracts"; "actual-services"; "pack-calls"; "pack-loops"; "pipeline-loops"; "split-hulls" ]
  in
  let rec_ = Pipeline_fixture.compile base (lower parsed) in
  let plain_copies = Pipeline_fixture.compile base (lower copied) in
  let win = Pipeline_fixture.compile (base @ [ "call-windows" ]) (lower copied) in
  Pipeline_fixture.dump "rank recursion" rec_;
  Pipeline_fixture.dump "rank copies" plain_copies;
  Pipeline_fixture.dump "rank copies windows" win;
  let runtime = Pipeline_fixture.runtime in
  let t0 = runtime rec_ and t1 = runtime plain_copies and t2 = runtime win in
  Printf.printf "lookup tree of depth 2: recursion %d ns, copies %d ns, copies with call-windows %d ns\n" t0
    t1 t2;
  check "copies with call-windows overlap a node with its children" (t2 < t0);
  print_endline "rank copies: a recursion at a literal rank is a call chain the scheduler can overlap"
