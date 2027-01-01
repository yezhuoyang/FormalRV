(* Calls of one gadget side by side.

   Two calls of a power product whose address words and product words differ (Gidney2025's phaseup:
   `powerProduct(3, 1625, 1631)`, `powerProduct(3, 1628, 1639)`).  `split-hulls` keeps a hull's top
   exact: without it the first call's hull reaches the second's blocks and they run in part in
   series; with it they start together.

   `call-windows`: two calls that share one qubit, the first using it only early and the second only
   late.  Without the option the second follows the first; with it they overlap, the order on the
   shared qubit is kept, and the first statement after them still waits for the blocks it reads. *)
open Formalrv_compile
open Sys_ast

let test = "call halves"
let check label ok = if not ok then Pipeline_fixture.fail test label

let halves =
  String.concat "\n"
    [
      "code surface d=3";
      "gadget pp(k, addrBase, ppBase):";
      "  for 1 <= i < k:";
      "    for 1 <= S < 2^(i):";
      "      prepare |Y+> -> anc[9·i+S]";
      "      measure Z q[S+ppBase] Z anc[9·i+S] -> m[18·i+2·S]";
      "      measure Z q[addrBase+i] X anc[9·i+S] -> m[18·i+2·S+1]";
      "      measure X q[S+ppBase+2^(i)] Z anc[9·i+S] -> m[100+18·i+2·S]";
      "      measure X anc[9·i+S] -> m[100+18·i+2·S+1]";
      "";
      "program[q: 22, c: 200]:";
      "  pp(3, 0, 6) @ id()";
      "  pp(3, 3, 14) @ id()";
      "";
    ]

(* cell: the shared qubit [s] first, then its own qubit a long while; or the other way round *)
let windows =
  String.concat "\n"
    [
      "code surface d=3";
      "gadget early(s, a):";
      "  prepare |Y+> -> anc[0]";
      "  measure Z q[s] Z anc[0] -> m[0]";
      "  measure X anc[0] -> m[1]";
      "  prepare |Y+> -> anc[1]";
      "  measure Z q[a] Z anc[1] -> m[2]";
      "  measure X anc[1] -> m[3]";
      "";
      "gadget late(s, a):";
      "  prepare |Y+> -> anc[0]";
      "  measure Z q[a] Z anc[0] -> m[0]";
      "  measure X anc[0] -> m[1]";
      "  prepare |Y+> -> anc[1]";
      "  measure Z q[s] Z anc[1] -> m[2]";
      "  measure X anc[1] -> m[3]";
      "";
      "program[q: 3, c: 8]:";
      "  early(0, 1) @ id()";
      "  late(0, 2) @ id()";
      "";
    ]

(* a record published early: the first call reads a block, then re-encodes a patch of its own for a
   long while; the second reads the record and touches neither (Jacinto2026 F24: the uncompute's
   outcome at its decode, the re-encoding off the path) *)
let published =
  String.concat "\n"
    [
      "code surface d=3";
      "gadget pub(a):";
      "  measure Z q[a] -> c[0]";
      "  prepare |Y+> -> anc[0]";
      "  measure Z q[a] Z anc[0] -> m[0]";
      "  measure X anc[0] -> m[1]";
      "";
      "gadget use(b):";
      "  when c[0]:";
      "    frame X q[b]";
      "  prepare |Y+> -> anc[0]";
      "  measure Z q[b] Z anc[0] -> m[0]";
      "  measure X anc[0] -> m[1]";
      "";
      "program[q: 2, c: 8]:";
      "  pub(0) @ id()";
      "  use(1) @ id()";
      "";
    ]

let rec calls : prog -> (string * int) list = function
  | Seq (a, b) -> calls a @ calls b
  | Call (name, _, at) -> [ (name, match Gexpr.fold at with Gexpr.Lit n -> n | _ -> -1) ]
  | _ -> []

let at o name = List.assoc name (calls o.Compile_output.file.body)

let () =
  Parameter_point.point := Some [];
  let base = [ "derive-contracts"; "actual-services"; "pack-calls"; "pack-loops"; "pipeline-loops" ] in
  let text src wires = Pipeline_fixture.fresh_zero ~test (Pipeline_fixture.qec ~test ~wires src) in
  let h = text halves 22 in
  let serial = Pipeline_fixture.compile base h
  and split = Pipeline_fixture.compile (base @ [ "split-hulls" ]) h in
  (match (calls serial.Compile_output.file.body, calls split.Compile_output.file.body) with
  | [ (_, 0); (_, t0) ], [ (_, 0); (_, t1) ] ->
      Printf.printf "power product halves: second call at %d ns without `split-hulls`, %d ns with it\n" t0 t1;
      check "without `split-hulls` the second half waits" (t0 > 0);
      check "with it the two halves start together" (t1 = 0)
  | _ -> check "two calls at the program's top" false);
  Pipeline_fixture.dump "halves" split;
  (* a level's clock: `exact-clocks` keeps the -2P of the trip's (2^i - 2) P + S *)
  let dyadic = base @ [ "split-hulls"; "dyadic-clocks"; "closed-spans" ] in
  let loose = Pipeline_fixture.compile dyadic h
  and exact = Pipeline_fixture.compile (dyadic @ [ "exact-clocks" ]) h in
  Pipeline_fixture.dump "halves exact" exact;
  let span o =
    match calls o.Compile_output.file.body with
    | [ (_, 0); (_, 0) ] -> Pipeline_fixture.runtime o
    | _ ->
        check "two halves together" false;
        0
  in
  let l = span loose and e = span exact in
  Printf.printf "power product with dyadic level clocks: %d ns, with `exact-clocks` %d ns\n" l e;
  check "the exact clock has no idle tail" (e < l);
  let w = text windows 3 in
  let plain = Pipeline_fixture.compile base w
  and win = Pipeline_fixture.compile (base @ [ "call-windows" ]) w in
  Pipeline_fixture.dump "call windows" win;
  let t0 = at plain "late" and t1 = at win "late" in
  Printf.printf "call windows: the second call at %d ns without the option, %d ns with it\n" t0 t1;
  check "without the option the second call waits for the first's whole span" (t0 > 0);
  check "with it the second call overlaps the first" (t1 < t0);
  check "the first call stays at the start" (at win "early" = 0);
  let p = text published 2 in
  let plain = Pipeline_fixture.compile base p
  and win = Pipeline_fixture.compile (base @ [ "call-windows" ]) p in
  Pipeline_fixture.dump "published record" win;
  let t0 = at plain "use" and t1 = at win "use" in
  Printf.printf "a record published early: the reader at %d ns without the option, %d ns with it\n" t0 t1;
  check "the reader starts before the writer's patch work ends" (t1 < t0);
  print_endline "call halves: calls overlap where their footprints and windows allow"
