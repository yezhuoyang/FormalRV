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

let symbolic_src = "params hot, m\ncode surface d=3\ngadget coldpair():\n  measure Z data[0] Z data[1] -> c[0]\n\
                    program[q: hot + 2*m, c: 2]:\n  for 0 <= i < hot:\n    measure Z data[i] -> c[0]\n\
                    \  for 0 <= j < m:\n    coldpair() @ shift(hot + 2*j)\n"
let symbolic_layout = "Hot surface d=3 wires=[0, hot)\nCold YokedSurface2D_d3_w4 d=12 wires=[hot, hot + 2*m)\n"

let write path text = let oc = open_out_bin path in output_string oc text; close_out oc
let read path = Artifact_io.read_file path

let () =
  let exe, fixture = match Sys.argv with
    | [| _; e; f |] -> e, f | _ -> failwith "usage: check_requires_tool CHECK_QEC_REQUIRES.exe FIXTURE.qec" in
  let yoked = (Qec_text_input.parse (read fixture)).Qec_ast.codes in
  let src = { (Qppm_parse.parse_file symbolic_src) with Qppm_ast.codes_decl = yoked } in
  let layout = Code_layout.parse ~declared:yoked symbolic_layout in
  let surface = Code.resolve ~declared:yoked "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout surface src in
  let qec = Qec_print.render r.Rules1.file in
  check "the fixture carries its layout obligations" (has qec "  requires 0 < hot \xe2\x88\xa7 hot < hot + 2*m\n");
  write "requires_fixture.qec" qec;
  let run ?(limit = []) name qec_path inputs =
    write (name ^ ".inputs") inputs;
    let out = name ^ ".out" in
    let fd = Unix.openfile out [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o644 in
    let pid = Unix.create_process exe (Array.of_list ([ exe; qec_path; "--inputs"; name ^ ".inputs" ] @ limit))
        Unix.stdin fd fd in
    let code = match snd (Unix.waitpid [] pid) with Unix.WEXITED c -> c | _ -> -1 in
    Unix.close fd;
    let text = read out in
    Printf.printf "---- %s (exit %d)\n%s" name code text;
    (code, text) in
  (* both families nonempty *)
  let code, out = run "nonempty" "requires_fixture.qec" "# Hot 3 blocks, Cold 5\nhot=3\nm=5\n" in
  check "nonempty: exit 0" (code = 0);
  check "nonempty: both conjuncts hold" (has out "holds               0 < hot" && has out "holds               hot < hot + 2*m"
                                         && has out "summary: 2 hold, 0 fail, 0 not decidable here");
  (* the Cold family empty *)
  let code, out = run "cold_empty" "requires_fixture.qec" "hot=3\nm=0\n" in
  check "Cold empty: exit 1" (code = 1);
  check "Cold empty: hot < hot + 2*m fails, with its values"
    (has out "fails               hot < hot + 2*m" && has out "[3 < 3 is false]" && has out "holds               0 < hot");
  (* the Hot family empty *)
  let code, out = run "hot_empty" "requires_fixture.qec" "hot=0\nm=5\n" in
  check "Hot empty: exit 1" (code = 1);
  check "Hot empty: 0 < hot fails" (has out "fails               0 < hot" && has out "[0 < 0 is false]");
  (* an unbound parameter is not a truth *)
  let code, out = run "unbound" "requires_fixture.qec" "hot=3\n" in
  check "unbound: exit 3" (code = 3);
  check "unbound: not decidable, naming the parameter" (has out "not decidable here  hot < hot + 2*m" && has out "no input binds `m`");
  (* more conjuncts on the same gadget: its formals at its calls, quantifiers, tables *)
  let all = "\xe2\x88\x80" and conj = " \xe2\x88\xa7 " in
  let extra = String.concat conj
      [ "0 < hot"; "hot < hot + 2*m"
      ; "rv_database < hot + 2*m"                       (* a formal: at each call hot + 2*j *)
      ; "hot + 2*m < rv_database + 2"                   (* false at every call but the last *)
      ; "(" ^ all ^ " i < 2000000 . i < hot + 2000000)"  (* true, and too large to enumerate *)
      ; "(" ^ all ^ " i < hot . U[i] < 5)"               (* an explicit table *)
      ; "(" ^ all ^ " i < hot . T[i] < 5)"               (* a bounded table *)
      ; "(" ^ all ^ " i < hot . i < hot)" ] in
  let old_line = "  requires 0 < hot \xe2\x88\xa7 hot < hot + 2*m\n" in
  let k = let n = String.length old_line in
    let rec go i = if String.sub qec i n = old_line then i else go (i + 1) in go 0 in
  let more = String.sub qec 0 k ^ "  requires " ^ extra ^ "\n"
             ^ String.sub qec (k + String.length old_line) (String.length qec - k - String.length old_line) in
  write "requires_more.qec" more;
  let code, out = run "more" "requires_more.qec" "hot=3\nm=5\nU=[1,2,3]\nT=bound[3,0,4]\n" in
  check "more: a conjunct fails, so exit 1" (code = 1);
  check "more: a formal is read at the gadget's calls"
    (has out "holds               rv_database < hot + 2*m" && has out "[at the 5 distinct calls of `coldpair` from the program]");
  check "more: a conjunct false at a call fails, naming the call"
    (has out "fails               hot + 2*m < rv_database + 2" && has out "[at the call coldpair(rv_database=");
  check "more: a quantifier over more than 10^6 values is not decided"
    (has out "not decidable here  (\xe2\x88\x80 i < 2000000 . i < hot + 2000000)" && has out "not decided by enumeration");
  check "more: a quantifier over an explicit table is decided" (has out "holds               (\xe2\x88\x80 i < hot . U[i] < 5)");
  check "more: a bounded table is never decided, although every table within its bounds satisfies the conjunct"
    (has out "not decidable here  (\xe2\x88\x80 i < hot . T[i] < 5)" && has out "`T` is a bound[...] table");
  check "more: a small quantifier is enumerated" (has out "holds               (\xe2\x88\x80 i < hot . i < hot)");
  check "more: the counts" (has out "summary: 5 hold, 1 fail, 2 not decidable here");
  (* the same quantifier under a smaller limit *)
  let code, out = run ~limit:[ "--limit"; "2" ] "limit" "requires_fixture.qec" "hot=3\nm=5\n" in
  check "limit: the conjuncts without quantifiers still hold" (code = 0 && has out "summary: 2 hold");
  let code, out = run ~limit:[ "--limit"; "2" ] "limit_more" "requires_more.qec" "hot=3\nm=5\nU=[1,2,3]\nT=bound[3,0,4]\n" in
  check "limit 2: the quantifiers over hot = 3 values and the 5 calls are no longer decided (exit 3: nothing fails, nothing is called true)"
    (code = 3 && has out "not decidable here  (\xe2\x88\x80 i < hot . i < hot)"
     && has out "not decidable here  (\xe2\x88\x80 i < hot . U[i] < 5)");
  (* calls beyond the limit: a conjunct over formals that every call site passes closed arguments is evaluated
     once per site (the window-copy pins, `x = 5`); false at such a site, it is not decidable (the site may not be
     reached); over a formal a site binds to its loop variable, it stays not decidable *)
  let sites_src = "params m\ncode surface d=1\ngadget leaf(x):\n  frame X data[x]\ngadget step(y):\n  frame X data[y]\n\
                   program[q: m + 8, c: 2]:\n  for 0 <= j < m:\n    leaf(5)\n  for 0 <= j < m:\n    step(j)\n" in
  let lowered = (Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file sites_src)).Rules1.file in
  let with_requires n text (g : Qec_ast.gadget) =
    if g.Qec_ast.gname = n then { g with Qec_ast.grequires = Requires.parse text } else g in
  let lowered = { lowered with Qec_ast.gadgets = List.map (fun g -> with_requires "step" "y < m"
      (with_requires "leaf" ("x = 5" ^ conj ^ "x < 5") g)) lowered.Qec_ast.gadgets } in
  write "requires_sites.qec" (Qec_print.render lowered);
  let code, out = run ~limit:[ "--limit"; "3" ] "sites" "requires_sites.qec" "m=10\n" in
  check "sites: nothing fails, something is not decided (exit 3)" (code = 3);
  check "sites: a pin over closed arguments holds at every call site"
    (has out "holds               x = 5" && has out "[at every call site of `leaf` (1), whose arguments for x are closed");
  check "sites: false at a closed site is not decidable, never failing"
    (has out "not decidable here  x < 5" && has out "false at a call site in `program` whose arguments are closed (x=5)");
  check "sites: a formal bound to a loop variable is not decided" (has out "not decidable here  y < m");
  print_endline "check_qec_requires: nonempty and empty families, calls, quantifier limit and bounded tables passed"
