(* `check_qec_requires` (compiler/bin): the `requires` of a `.qec` evaluated at concrete inputs.

   The two-family fixture of `multicode_sys` (Hot surface d=3 over `hot` wires, Cold the yoked
   code over `2*m` wires) carries its layout's obligations, `0 < hot` and `hot < hot + 2*m`, as
   the `requires` of `coldpair`.  The tool must report: both hold where both families are
   nonempty; the one that fails where a family is empty; a conjunct over the gadget's formals at
   its calls; and "not decidable here", never "holds", for a quantifier over more than the limit
   and for any read of a `bound[...]` table. *)
open Formalrv_compile

let check label ok = if not ok then failwith ("check_qec_requires: " ^ label)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let symbolic_src =
  "params hot, m\n\
   code surface d=3\n\
   gadget coldpair():\n\
  \  measure Z data[0] Z data[1] -> c[0]\n\
   program[q: hot + 2*m, c: 2]:\n\
  \  for 0 <= i < hot:\n\
  \    measure Z data[i] -> c[0]\n\
  \  for 0 <= j < m:\n\
  \    coldpair() @ shift(hot + 2*j)\n"

let symbolic_layout =
  "Hot surface d=3 wires=[0, hot)\nCold YokedSurface2D_d3_w4 d=12 wires=[hot, hot + 2*m)\n"

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let read path = Artifact_io.read_file path

let () =
  let exe, fixture =
    match Sys.argv with
    | [| _; e; f |] -> (e, f)
    | _ -> failwith "usage: check_requires_tool CHECK_QEC_REQUIRES.exe FIXTURE.qec"
  in
  let yoked = (Qec_text_input.parse (read fixture)).Qec_ast.codes in
  let src = { (Qppm_parse.parse_file symbolic_src) with Qppm_ast.codes_decl = yoked } in
  let layout = Code_layout.parse ~declared:yoked symbolic_layout in
  let surface = Code.resolve ~declared:yoked "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  let qec = Qec_print.render r.Rules1.file in
  check "the fixture carries its layout obligations"
    (has qec "  requires 0 < hot \xe2\x88\xa7 hot < hot + 2*m\n");
  write "requires_fixture.qec" qec;
  let run ?(limit = []) name qec_path inputs =
    write (name ^ ".inputs") inputs;
    let code, text =
      Test_support.run_program ~log:(name ^ ".out") exe ([ qec_path; "--inputs"; name ^ ".inputs" ] @ limit)
    in
    Printf.printf "---- %s (exit %d)\n%s" name code text;
    (code, text)
  in
  (* both families nonempty *)
  let code, out = run "nonempty" "requires_fixture.qec" "# Hot 3 blocks, Cold 5\nhot=3\nm=5\n" in
  check "nonempty: exit 0" (code = 0);
  check "nonempty: both conjuncts hold"
    (has out "holds               0 < hot"
    && has out "holds               hot < hot + 2*m"
    && has out "summary: 2 hold, 0 fail, 0 not decidable here");
  (* the Cold family empty *)
  let code, out = run "cold_empty" "requires_fixture.qec" "hot=3\nm=0\n" in
  check "Cold empty: exit 1" (code = 1);
  check "Cold empty: hot < hot + 2*m fails, with its values"
    (has out "fails               hot < hot + 2*m"
    && has out "[3 < 3 is false]"
    && has out "holds               0 < hot");
  (* the Hot family empty *)
  let code, out = run "hot_empty" "requires_fixture.qec" "hot=0\nm=5\n" in
  check "Hot empty: exit 1" (code = 1);
  check "Hot empty: 0 < hot fails" (has out "fails               0 < hot" && has out "[0 < 0 is false]");
  (* an unbound parameter is not evaluated; here the conjunct is proved at the gadget's one call site instead: the
     call is inside the loop over j < m, so m is at least 1 wherever the call is made *)
  let code, out = run "unbound" "requires_fixture.qec" "hot=3\n" in
  check "unbound: exit 0" (code = 0);
  check "unbound: proved at the call site, not evaluated"
    (has out "holds               hot < hot + 2*m"
    && has out "[proved at every call site of `coldpair` (1)"
    && has out "no input binds `m`" && has out "proofs: 1 of the conjuncts");
  (* more conjuncts on the same gadget: its formals at its calls, quantifiers, tables *)
  let all = "\xe2\x88\x80" and conj = " \xe2\x88\xa7 " in
  let extra =
    String.concat conj
      [
        "0 < hot";
        "hot < hot + 2*m";
        "rv_database < hot + 2*m" (* a formal: at each call hot + 2*j *);
        "hot + 2*m < rv_database + 2" (* false at every call but the last *);
        "(" ^ all
        ^ " i < 2000000 . i < hot + 2000000)" (* true, too large to enumerate: proved at the call site *);
        "(" ^ all ^ " i < 2000000 . U[i] < 5)" (* too large to enumerate, and not provable *);
        "(" ^ all ^ " i < hot . U[i] < 5)" (* an explicit table *);
        "(" ^ all ^ " i < hot . T[i] < 5)" (* a bounded table *);
        "(" ^ all ^ " i < hot . i < hot)";
      ]
  in
  let old_line = "  requires 0 < hot \xe2\x88\xa7 hot < hot + 2*m\n" in
  let k =
    let n = String.length old_line in
    let rec go i = if String.sub qec i n = old_line then i else go (i + 1) in
    go 0
  in
  let more =
    String.sub qec 0 k ^ "  requires " ^ extra ^ "\n"
    ^ String.sub qec (k + String.length old_line) (String.length qec - k - String.length old_line)
  in
  write "requires_more.qec" more;
  let code, out = run "more" "requires_more.qec" "hot=3\nm=5\nU=[1,2,3]\nT=bound[3,0,4]\n" in
  check "more: a conjunct fails, so exit 1" (code = 1);
  check "more: a formal is read at the gadget's calls"
    (has out "holds               rv_database < hot + 2*m"
    && has out "[at the 5 distinct calls of `coldpair` from the program]");
  check "more: a conjunct false at a call fails, naming the call"
    (has out "fails               hot + 2*m < rv_database + 2" && has out "[at the call coldpair(rv_database=");
  check
    "more: a quantifier over more than 10^6 values is not enumerated; what follows from its range is proved \
     at the call site"
    (has out "holds               (\xe2\x88\x80 i < 2000000 . i < hot + 2000000)"
    && has out "[proved at every call site of `coldpair` (1)");
  check "more: and what does not follow is not decided"
    (has out "not decidable here  (\xe2\x88\x80 i < 2000000 . U[i] < 5)"
    && has out "not decided by enumeration");
  check "more: a quantifier over an explicit table is decided"
    (has out "holds               (\xe2\x88\x80 i < hot . U[i] < 5)");
  check
    "more: a bounded table is never decided, although every table within its bounds satisfies the conjunct"
    (has out "not decidable here  (\xe2\x88\x80 i < hot . T[i] < 5)" && has out "`T` is a bound[...] table");
  check "more: a small quantifier is enumerated"
    (has out "holds               (\xe2\x88\x80 i < hot . i < hot)");
  check "more: the counts" (has out "summary: 6 hold, 1 fail, 2 not decidable here");
  (* the same quantifier under a smaller limit *)
  let code, out = run ~limit:[ "--limit"; "2" ] "limit" "requires_fixture.qec" "hot=3\nm=5\n" in
  check "limit: the conjuncts without quantifiers still hold" (code = 0 && has out "summary: 2 hold");
  let code, out =
    run ~limit:[ "--limit"; "2" ] "limit_more" "requires_more.qec" "hot=3\nm=5\nU=[1,2,3]\nT=bound[3,0,4]\n"
  in
  check
    "limit 2: the quantifier over a table is no longer decided; the one that follows from its range is \
     proved (exit 3: nothing fails)"
    (code = 3
    && has out "holds               (\xe2\x88\x80 i < hot . i < hot)"
    && has out "not decidable here  (\xe2\x88\x80 i < hot . U[i] < 5)");
  (* calls beyond the limit: a conjunct is evaluated on the values its formals take over the call sites (the
     window-copy pins, `x = 5`); false on one of them, it is not decidable (the site may not be reached); over a
     formal a site binds to the index of a loop of more trips than the limit, it is proved at the site from the
     loop's range *)
  let sites_src =
    "params m\n\
     code surface d=1\n\
     gadget leaf(x):\n\
    \  frame X data[x]\n\
     gadget step(y):\n\
    \  frame X data[y]\n\
     program[q: m + 8, c: 2]:\n\
    \  for 0 <= j < m:\n\
    \    leaf(5)\n\
    \  for 0 <= j < m:\n\
    \    step(j)\n"
  in
  let lowered = (Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file sites_src)).Rules1.file in
  let with_requires n text (g : Qec_ast.gadget) =
    if g.Qec_ast.gname = n then { g with Qec_ast.grequires = Requires.parse text } else g
  in
  let lowered =
    {
      lowered with
      Qec_ast.gadgets =
        List.map
          (fun g -> with_requires "step" "y < m" (with_requires "leaf" ("x = 5" ^ conj ^ "x < 5") g))
          lowered.Qec_ast.gadgets;
    }
  in
  write "requires_sites.qec" (Qec_print.render lowered);
  let code, out = run ~limit:[ "--limit"; "3" ] "sites" "requires_sites.qec" "m=10\n" in
  check "sites: nothing fails, something is not decided (exit 3)" (code = 3);
  check "sites: a pin holds on the values over the call sites"
    (has out "holds               x = 5" && has out "[at the 1 value of (x) over the call sites of `leaf`");
  check "sites: false on a value of a call site is not decidable, never failing"
    (has out "not decidable here  x < 5"
    && has out "false at x=5, values of a call site: 5 < 5 is false; that site may not be reached");
  check "sites: a formal bound to the index of a long loop is proved at the call site from the loop's range"
    (has out "holds               y < m"
    && has out "[proved at every call site of `step` (1)"
    && has out "proofs: 1 of the conjuncts that hold are proved at call sites");
  (* values over the call sites: 200 distinct calls under a limit of 100, four values of x; the trip j = 4, where
     the argument is 0, is inside a loop that runs no trip there and is left out *)
  let values_src =
    "params m\n\
     code surface d=1\n\
     gadget leaf(x, y):\n\
    \  frame X data[x]\n\
     program[q: m + 400, c: 2]:\n\
    \  for 0 <= j < m:\n\
    \    for 0 <= i < 50:\n\
    \      for 0 <= g < 1 - (1 - (m - (j + 2))):\n\
    \        leaf(m - (j + 2), 50*j + i)\n"
  in
  let lowered = (Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file values_src)).Rules1.file in
  let lowered =
    {
      lowered with
      Qec_ast.gadgets = List.map (with_requires "leaf" "1 \xe2\x89\xa4 x") lowered.Qec_ast.gadgets;
    }
  in
  write "requires_values.qec" (Qec_print.render lowered);
  let code, out = run ~limit:[ "--limit"; "100" ] "values" "requires_values.qec" "m=6\n" in
  check
    "values: a formal with four values over 200 calls is decided on its values, the empty loop's trip left \
     out"
    (code = 0
    && has out "holds               1 \xe2\x89\xa4 x"
    && has out "[at the 4 values of (x) over the call sites of `leaf`");
  (* a proof at a call site counts only when the caller's own conjuncts hold *)
  let chain_src =
    "params m\n\
     code surface d=1\n\
     gadget leaf(x):\n\
    \  frame X data[x]\n\
     gadget mid(n):\n\
    \  for 0 <= t < n:\n\
    \    leaf(t)\n\
     program[q: m + 8, c: 2]:\n\
    \  for 0 <= j < m:\n\
    \    mid(j)\n"
  in
  let chain mid_requires =
    let lowered = (Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file chain_src)).Rules1.file in
    Qec_print.render
      {
        lowered with
        Qec_ast.gadgets =
          List.map
            (fun g -> with_requires "mid" mid_requires (with_requires "leaf" "x < m" g))
            lowered.Qec_ast.gadgets;
      }
  in
  write "requires_chain.qec" (chain "n \xe2\x89\xa4 m");
  let code, out = run ~limit:[ "--limit"; "3" ] "chain" "requires_chain.qec" "m=10\n" in
  check "chain: the callee's conjunct is proved from the caller's, the caller's from the loop's range"
    (code = 0 && has out "holds               x < m"
    && has out "holds               n \xe2\x89\xa4 m"
    && has out "summary: 2 hold, 0 fail, 0 not decidable here"
    && has out "proofs: 2 of the conjuncts");
  write "requires_chain_open.qec" (chain ("n \xe2\x89\xa4 m" ^ conj ^ "n < 5"));
  let code, out = run ~limit:[ "--limit"; "3" ] "chain_open" "requires_chain_open.qec" "m=10\n" in
  check "chain: with a conjunct of the caller open, the proof that rests on the caller is not counted"
    (code = 3 && has out "not decidable here  n < 5" && has out "not decidable here  x < m"
    && has out "but not every precondition of mid is established");
  (* The compiler's native witness evaluator keeps its refusal behavior; the
     exact instance uses that same traversal, with bounded arithmetic. *)
  let native e = Gexpr.idx_eval (fun _ -> failwith "unbound test name") e in
  let refused f = match f () with _ -> false | exception Gexpr.Refused _ -> true in
  let failed message f = match f () with _ -> false | exception Failure m -> m = message in
  check "native literal behavior is unchanged" (native (Gexpr.Lit (-1)) = -1);
  check "native addition still refuses overflow" (refused (fun () -> native Gexpr.(Add (Lit max_int, Lit 1))));
  check "native multiplication still refuses negative operands"
    (refused (fun () -> native Gexpr.(Mul (Lit (-1), Lit 0))));
  check "native division by zero diagnostic is unchanged"
    (failed "index division by zero" (fun () -> native Gexpr.(Div (Lit 1, Lit 0))));
  check "native remainder by zero diagnostic is unchanged"
    (failed "index remainder by zero" (fun () -> native Gexpr.(Mod (Lit 1, Lit 0))));
  let two2048 = Z.shift_left Z.one 2048 in
  let exact ?(max_bits = 1_000_000) ?(limit = 1_000_000) e =
    Gexpr.idx_eval_z ~max_bits ~limit
      (function
        | "N" -> Z.pred two2048
        | "T[0]" -> Z.pred two2048
        | "T[1]" -> two2048
        | name -> failwith ("unbound test name " ^ name))
      e
  in
  check "exact power retains a 2049-bit result" (Z.equal (exact Gexpr.(Pow (Lit 2, Lit 2048))) two2048);
  check "large multiplication, division and remainder stay exact"
    (Z.equal (exact Gexpr.(Mod (Add (Mul (Var "N", Lit 7), Lit 3), Var "N"))) (Z.of_int 3));
  check "large table maximum retains exact table values"
    (Z.equal (exact Gexpr.(TableMax ("T", Lit 2))) two2048);
  check "bounded sums preserve lexical binding"
    (Z.equal (exact Gexpr.(Sum ("i", Lit 2, Sum ("j", Var "i", Var "i")))) Z.one);
  check "nested enumerations enforce their own bound"
    (refused (fun () -> exact ~limit:2 Gexpr.(Sum ("i", Lit 1, Sum ("j", Lit 3, Var "i")))));
  check "oversized power refuses before materializing it"
    (refused (fun () -> exact ~max_bits:128 Gexpr.(Pow (Lit 2, Lit max_int))));
  check "oversized multiplication refuses"
    (refused (fun () -> exact ~max_bits:8 Gexpr.(Mul (Lit 255, Lit 255))));
  check "large exponent with unit base is harmless" (Z.equal (exact Gexpr.(Pow (Lit 1, Var "N"))) Z.one);
  check "exact negative input refuses" (refused (fun () -> exact (Gexpr.Lit (-1))));
  check "exact division by zero stays undecidable"
    (failed "index division by zero" (fun () -> exact Gexpr.(Div (Lit 1, Lit 0))));
  (* A public-scale natural reaches the carried entry predicate, and also a
     formal through a two-trip loop whose starting index exceeds max_int.
     These are compiler fixtures, not a substitute paper workload. *)
  let large_src =
    "params N, bits\n\
     code surface d=1\n\
     gadget leaf(x):\n\
    \  frame X data[0]\n\
     gadget entry():\n\
    \  for N <= i < N + 2:\n\
    \    leaf(i)\n\
     program[q: 1, c: 1]:\n\
    \  entry()\n"
  in
  let large_lowered =
    (Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file large_src)).Rules1.file
  in
  let large_qec predicate =
    Qec_print.render
      {
        large_lowered with
        Qec_ast.gadgets =
          List.map
            (fun g ->
              with_requires "entry" predicate (with_requires "leaf" ("N <= x" ^ conj ^ "x < N + 2") g))
            large_lowered.Qec_ast.gadgets;
      }
  in
  (* Keep the paper's parameterized power: the source contract parser's
     native constant folder still refuses an oversized literal power. *)
  write "requires_large.qec"
    (large_qec (String.concat conj [ "2^(bits - 1) <= N"; "N < 2^bits"; "N % 2 = 1" ]));
  let code, out =
    run ~limit:[ "--limit"; "4" ] "large" "requires_large.qec"
      ("bits=2048\nN=" ^ Z.to_string (Z.pred two2048) ^ "\n")
  in
  check "large input and formal loop values are decided exactly"
    (code = 0
    && has out "summary: 5 hold, 0 fail, 0 not decidable here"
    && has out "at the 2 distinct calls of `leaf` from the program");
  let code, out =
    run "large_false" "requires_large.qec" ("bits=2048\nN=" ^ Z.to_string (Z.succ two2048) ^ "\n")
  in
  check "a false 2048-bit upper bound fails instead of becoming unknown"
    (code = 1
    && has out "fails               N < 2^bits"
    && has out "summary: 4 hold, 1 fail, 0 not decidable here");
  let code, out = run "large_missing" "requires_large.qec" "bits=2048\n" in
  check "a missing large input is still unknown" (code = 3 && has out "no input binds `N`");
  write "requires_power_limit.qec" (large_qec "2^N = 0");
  let code, out = run "large_power" "requires_power_limit.qec" ("N=" ^ Z.to_string two2048 ^ "\n") in
  check "a huge input exponent produces an explicit resource refusal"
    (code = 3 && has out "natural index power exceeds the 1000000-bit evaluator limit");
  write "requires_large_table.qec" (large_qec "T[0] = N");
  let code, out =
    run "large_table" "requires_large_table.qec"
      ("N=" ^ Z.to_string two2048 ^ "\nT=[" ^ Z.to_string two2048 ^ "]\n")
  in
  check "large table elements are exact" (code = 0 && has out "holds               T[0] = N");
  write "requires_large_index.qec" (large_qec "T[N] = 0");
  let code, out = run "large_index" "requires_large_index.qec" ("N=" ^ Z.to_string two2048 ^ "\nT=[0]\n") in
  check "large table indices are checked before native conversion"
    (code = 3 && has out "outside the supplied table (1 entries)");
  let code, out = run "reversed_bound" "requires_large_index.qec" "N=1\nT=bound[2,5,4]\n" in
  check "bounded input tables reject reversed endpoints"
    (code = 2 && has out "bounded table lower endpoint exceeds its upper endpoint");
  print_endline
    "check_qec_requires: native refusals, bounded exact naturals, families, calls, quantifier limits and \
     tables passed"
