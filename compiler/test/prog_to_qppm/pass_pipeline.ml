(* The pass-structured front end (docs/design/PROG_TO_QPPM_PASSES.md).

   1. P3–P6 compose on programs exercising every rule of every pass, and every
      rotation IR is run-maximal.  (`stored_programs.ml` compares the compiled text with the
      stored files, which Lean pins to its own pass chain.)
   2. The allocation contract (P6) holds on the ground unfolding at several
      parameter points, including a loop whose per-trip footprint depends on an
      outer binder; and it fails on a hand-broken allocation (anti-vacuity).
   3. P1 accepts the positive programs and refuses one negative control per
      defect class. *)

open Formalrv_compile

let fail fmt = Printf.ksprintf failwith fmt
let parse src = Progc.elaborate (Prog.parse_file src)

let bodies (f : Prog.prog_file) =
  List.map (fun (g : Prog.gadget_decl) -> (g.dname, g.dbody)) f.fgadgets
  @ List.map (fun (p : Prog.prog_decl) -> ("program", p.pbody)) f.fprograms

let header = "params n, k\nmap id()(i) = i\n"

let positives =
  [
    ( "leaf table and merges",
      header
      ^ "program[q: 4]:\n\
        \  X(0)\n\
        \  CX(0, 1)\n\
        \  CX(0, 1)\n\
        \  H(2)\n\
        \  H(2)\n\
        \  CCX(0, 1, 2)\n\
        \  Rz(3, 0)\n\
        \  Rz(3, 1)\n\
        \  Rz(3, 2)\n\
        \  Rz(3, 5)\n\
        \  Rz(3, n)\n\
        \  CZ(0, 1)\n" );
    ( "measurement, guards and three loop kinds",
      header
      ^ "gadget body[q: n + 1, c: n](n, r):\n\
        \  for 0 <= i < n:\n\
        \    H(i)\n\
        \    CX(i, n)\n\
        \    measure n -> c[r + i]\n\
        \    when c[r + i]:\n\
        \      X(n)\n\
        \      CCX(0, 1, n)\n\
        \  for n > j >= 0:\n\
        \    Rz(j, 2)\n\
        \  for 0 <= t < n headfirst:\n\
        \    CCX(t, t + 1, n)\n\
         program[q: n + 1, c: n]:\n\
        \  body(n, 0) @ id()\n" );
    ( "binder-dependent footprint",
      header
      ^ "gadget tri[q: n + 3](n):\n  for 0 <= i < n:\n    for 0 <= j < i:\n      CCX(0, 1, 2)\n    H(n)\n" );
    ( "parameter branch",
      header
      ^ "gadget sel[q: 3](k):\n\
        \  if (k >> 0) % 2 = 1:\n\
        \    CCX(0, 1, 2)\n\
        \  else:\n\
        \    H(0)\n\
        \    Rz(1, 2)\n\
        \  CCX(0, 1, 2)\n" );
    ( "calls and uncompute",
      header
      ^ "gadget pair[q: 3](a, b, t):\n\
        \  CCX(a, b, t)\n\
        \  CX(a, b)\n\
         program[q: 3]:\n\
        \  pair(0, 1, 2) @ id()\n\
        \  H(0)\n\
        \  uncompute pair(0, 1, 2) @ id()\n" );
    ( "record parity guard",
      header
      ^ "program[q: 3, c: 3]:\n\
        \  measure 0 -> c[0]\n\
        \  measure 1 -> c[1]\n\
        \  when \xe2\x8a\x95 i < 2 . (c[i] \xe2\x88\xa7 (5 >> i) % 2 = 1):\n\
        \    CCX(0, 1, 2)\n\
        \    H(0)\n" );
  ]

let witnesses =
  [ [ ("n", 0); ("k", 0) ]; [ ("n", 1); ("k", 1) ]; [ ("n", 3); ("k", 0) ]; [ ("n", 5); ("k", 3) ] ]

let () =
  let agree = ref 0 and ssa = ref 0 in
  List.iter
    (fun (name, src) ->
      let f = parse src in
      List.iter
        (fun (bn, c) ->
          let passes = Passes.to_ppm c in
          if not (Pass_ir.run_maximal (Pass_dict.run c)) then
            fail "%s / %s: rotation IR is not run-maximal" name bn;
          incr agree;
          List.iter
            (fun env ->
              let r = Ppm_ssa.check env passes in
              if not (Ppm_ssa.ok r) then
                fail "%s / %s: allocation contract violated: %s" name bn (Ppm_ssa.describe r);
              incr ssa)
            witnesses)
        (bodies f);
      match Prog_check.errors (Prog_check.check_file ~source:src (Prog.parse_file src)) with
      | [] -> ()
      | d :: _ -> fail "%s: P1 refused a good program: %s" name (Prog_check.diag_string d))
    positives;
  (* Anti-vacuity: the validator must see a broken allocation.  Re-prepare the
     first site of a quarter rotation inside a loop at a trip-independent index. *)
  let f = parse (List.assoc "measurement, guards and three loop kinds" positives) in
  let g = List.assoc "body" (bodies f) in
  let broken =
    Qppm_ast.map_exprs (fun e -> e) (Passes.to_ppm g) |> fun p ->
    let rec clobber (p : Qppm_ast.ast) : Qppm_ast.ast =
      match p with
      | Qppm_ast.PrepMagic (sp, _) -> Qppm_ast.PrepMagic (sp, Gexpr.Lit 0)
      | Qppm_ast.App (a, b) -> Qppm_ast.App (clobber a, clobber b)
      | Qppm_ast.ForRange (v, lo, hi, b) -> Qppm_ast.ForRange (v, lo, hi, clobber b)
      | Qppm_ast.Cond (c, b) -> Qppm_ast.Cond (c, clobber b)
      | x -> x
    in
    clobber p
  in
  if Ppm_ssa.ok (Ppm_ssa.check [ ("n", 3) ] broken) then
    fail "the allocation validator accepted a body that prepares anc[0] repeatedly";
  (* P1 negative controls: one per defect class. *)
  let negatives =
    [
      ("unbound variable", header ^ "program[q: 2]:\n  X(zz)\n");
      ("undefined gadget", header ^ "program[q: 2]:\n  nothere(0) @ id()\n");
      ("arity", header ^ "gadget g[q: 1](a):\n  X(a)\nprogram[q: 1]:\n  g(0, 1) @ id()\n");
      ("identical operands", header ^ "program[q: 2]:\n  CX(1, 1)\n");
      ("same wire", header ^ "program[q: 3]:\n  CCX(0, 2, 1 + 1)\n");
      ("symbolic identical operands", header ^ "gadget g[q: n](n, i):\n  CX(i, i)\n");
      ("duplicate gadget", header ^ "gadget g[q: 1](a):\n  X(a)\ngadget g[q: 1](a):\n  X(a)\n");
      ("duplicate formal", header ^ "gadget g[q: 1](a, a):\n  X(a)\n");
      ("reserved formal", header ^ "gadget g[q: 1](rv_a):\n  X(rv_a)\n");
      ("binder in lower bound", header ^ "gadget g[q: n](n):\n  for i <= i < n:\n    X(i)\n");
      ("control over a measurement", header ^ "program[q: 2, c: 1]:\n  ctrl 0:\n    measure 1 -> c[0]\n");
      ("control is an operand", header ^ "program[q: 2]:\n  ctrl 0:\n    X(0)\n");
      ("undeclared array", header ^ "program[q: 2]:\n  X(T[0])\n");
      ("a record in a fixed slot of a gadget", header ^ "gadget g[q: 1, c: 1]():\n  measure 0 -> c[0]\n");
      ("two record bases", header ^ "gadget g[q: 2, c: 2](r, s):\n  measure 0 -> c[r]\n  measure 1 -> c[s]\n");
      ( "record index off the record base",
        header ^ "gadget g[q: 2, c: 2](r):\n  measure 0 -> c[r]\n  measure 1 -> c[1]\n" );
      ( "record base passed on beside another",
        header ^ "gadget h[q: 1, c: 1](r):\n  measure 0 -> c[r]\n"
        ^ "gadget g[q: 2, c: 2](r, s):\n  measure 1 -> c[s]\n  h(r) @ id()\n" );
    ]
  in
  List.iter
    (fun (what, src) ->
      match Prog_check.errors (Prog_check.check_file ~source:src (Prog.parse_file src)) with
      | [] -> fail "P1 accepted the negative control `%s`" what
      | _ -> ())
    negatives;
  (* The slots of a unit may be written in any order. *)
  List.iter
    (fun (what, body) ->
      let src = header ^ body in
      match Prog_check.errors (Prog_check.check_file ~source:src (Prog.parse_file src)) with
      | [] -> ()
      | d :: _ -> fail "P1 refused `%s`: %s" what (Prog_check.diag_string d))
    [
      ( "the first slot above the record base",
        "gadget g[q: 2, c: 2](r):\n  measure 0 -> c[r + 1]\n  measure 1 -> c[r]\n" );
      ( "the first slot of a program above slot 0",
        "program[q: 2, c: 2]:\n  measure 0 -> c[1]\n  measure 1 -> c[0]\n" );
      ( "the first call above the record base",
        "gadget h[q: 1, c: 1](r):\n\
        \  measure 0 -> c[r]\n\
         gadget g[q: 2, c: 2](r):\n\
        \  h(r + 1) @ id()\n\
        \  measure 1 -> c[r]\n" );
      ("a descending loop", "gadget g[q: n, c: n](n, r):\n  for n > i >= 0:\n    measure i -> c[r + i]\n");
      ( "a doubling ladder",
        "gadget g[q: n, c: 2^n](n, r):\n  for 0 <= i < n:\n    measure i -> c[r + (2^i - 1) * 2^(n - i)]\n" );
    ];
  (* [W-Band] and [W-Once]: refused is what holds at every size, by that rule and by no other. *)
  let registers (d : Prog_check.diag) =
    List.exists
      (fun part -> Prog.contains_sub part d.msg)
      [ "is outside the declared register"; "is written twice"; "is written in every trip" ]
  in
  let one = "gadget h[q: 1, c: 1](r):\n  measure 0 -> c[r]\n" in
  let read = "gadget h[q: 1, c: 1](r):\n  when c[r]:\n    X(0)\n" in
  let outside_registers =
    [
      ("a wire above the register", "program[q: 2]:\n  X(5)\n");
      ("the first wire above a register of symbolic width", "gadget g[q: n](n):\n  X(n)\n");
      ("the last trip of a loop", "gadget g[q: n](n):\n  for 0 <= i < n:\n    X(i + 1)\n");
      ("the last trip of a loop between numbers", "program[q: 2]:\n  for 0 <= i < 3:\n    X(i)\n");
      ("the first trip of a mirrored loop", "gadget g[q: n](n):\n  for n > i >= 0:\n    X(n - i)\n");
      ( "the last trips of two loops",
        "gadget g[q: 2 * n](n):\n  for 0 <= i < n:\n    for 0 <= j < n:\n      X(i + j + 2)\n" );
      ("a measured wire above the register", "program[q: 2, c: 1]:\n  measure 2 -> c[0]\n");
      ("a record slot above the register", "program[q: 2, c: 1]:\n  measure 0 -> c[0]\n  measure 1 -> c[1]\n");
      ("a slot read above the register", "program[q: 2, c: 1]:\n  measure 0 -> c[0]\n  when c[1]:\n    X(0)\n");
      ("one slot in every trip", "program[q: 2, c: 1]:\n  for 0 <= i < 2:\n    measure i -> c[0]\n");
      ("one slot twice in sequence", "program[q: 2, c: 1]:\n  measure 0 -> c[0]\n  measure 1 -> c[0]\n");
      ( "one record base for two calls that measure",
        one ^ "program[q: 2, c: 1]:\n  h(0) @ id()\n  h(0) @ id()\n" );
      ("one record base in every trip", one ^ "program[q: 2, c: 1]:\n  for 0 <= i < 2:\n    h(0) @ id()\n");
    ]
  in
  List.iter
    (fun (what, body) ->
      let src = header ^ body in
      match Prog_check.errors (Prog_check.check_file ~source:src (Prog.parse_file src)) with
      | [ d ] when registers d -> ()
      | [] -> fail "P1 accepted the negative control `%s`" what
      | d :: _ -> fail "`%s` is not refused once by the register rules: %s" what (Prog_check.diag_string d))
    outside_registers;
  List.iter
    (fun (what, body) ->
      let src = header ^ body in
      match Prog_check.errors (Prog_check.check_file ~source:src (Prog.parse_file src)) with
      | [] -> ()
      | d :: _ -> fail "P1 refused `%s`: %s" what (Prog_check.diag_string d))
    [
      ("a wire that is inside for some sizes", "gadget g[q: n](n):\n  X(5)\n");
      ( "a branch that leaves out the last trip",
        "gadget g[q: n](n):\n  for 0 <= i < n:\n    if n - 1 - i != 0:\n      X(i + 1)\n" );
      ( "a loop variable with the name of the width",
        "gadget g[q: n](n):\n  for 0 <= n < 2:\n    if n != 0:\n      X(n)\n    X(n)\n" );
      ("a loop from one", "gadget g[q: n](n):\n  for 1 <= i < n:\n    CX(i - 1, i)\n");
      ("a loop that never runs", "program[q: 1]:\n  X(0)\n  for 2 <= i < 2:\n    X(i)\n");
      ( "a triangle of loops",
        "gadget g[q: n](n):\n  for 0 <= i < n:\n    for i + 1 <= j < n:\n      CX(i, j)\n" );
      ( "one slot in either arm of a branch",
        "gadget g[q: 2, c: 1](k, r):\n  if k != 0:\n    measure 0 -> c[r]\n  else:\n    measure 1 -> c[r]\n"
      );
      ("a slot for every trip", "gadget g[q: n, c: n](n, r):\n  for 0 <= i < n:\n    measure i -> c[r + i]\n");
      ( "a gadget that reads a record and declares none",
        "gadget h[q: 1](r):\n\
        \  when c[r]:\n\
        \    X(0)\n\
         program[q: 1, c: 1]:\n\
        \  measure 0 -> c[0]\n\
        \  h(0) @ id()\n" );
      ( "a record read in every trip",
        read ^ "program[q: 2, c: 1]:\n  measure 0 -> c[0]\n  for 0 <= i < 2:\n    h(0) @ id()\n" );
    ];
  let symbolic = header ^ "gadget g[q: n, c: 1](n, r):\n  for 0 <= i < n:\n    measure i -> c[r]\n" in
  (match Prog_check.check_file ~source:symbolic (Prog.parse_file symbolic) with
  | [ { sev = Prog_check.Obligation; msg; _ } ] when Prog.contains_sub "requires `n <= 1`" msg -> ()
  | ds ->
      fail "one slot in a symbolic number of trips must yield one obligation: %s"
        (String.concat "; " (List.map Prog_check.diag_string ds)));
  (* Obligations are recorded, not refused. *)
  let obl = Prog_check.check_file (Prog.parse_file (header ^ "gadget g[q: n](a, b):\n  CX(a, b)\n")) in
  if Prog_check.errors obl <> [] || Prog_check.obligations obl = [] then
    fail "a symbolic CX must yield an obligation `a != b`, not an error";
  (* S-CCZ (docs/design/CCZ_SELECTION_PASS.md): off by default; on, a Toffoli is one |CCZ>
     teleportation, and every positive program still meets the allocation contract. *)
  let rec preps sp (p : Qppm_ast.ast) : int =
    match p with
    | Qppm_ast.PrepMagic (s, _) -> if s = sp then 1 else 0
    | Qppm_ast.App (a, b) -> preps sp a + preps sp b
    | Qppm_ast.Cond (_, b) | Qppm_ast.ForRange (_, _, _, b) -> preps sp b
    | _ -> 0
  in
  let toffoli = Progc.elaborate (Prog.parse_file (header ^ "program[q: 3]:\n  CCX(0, 1, 2)\n")) in
  let tbody = List.assoc "program" (bodies toffoli) in
  let off = Passes.to_ppm tbody in
  if preps Qppm_ast.CczState off <> 0 || preps Qppm_ast.TState off <> 7 then
    fail "without S-CCZ a Toffoli must be seven |T> injections";
  let cczs = ref 0 in
  Pass_select.ccz_enabled := true;
  Fun.protect
    ~finally:(fun () -> Pass_select.ccz_enabled := false)
    (fun () ->
      let on = Passes.to_ppm tbody in
      if preps Qppm_ast.CczState on <> 1 || preps Qppm_ast.TState on <> 0 then
        fail "with S-CCZ a Toffoli must be one |CCZ> and no |T>";
      List.iter
        (fun (name, src) ->
          List.iter
            (fun (bn, c) ->
              let p = Passes.to_ppm c in
              cczs := !cczs + preps Qppm_ast.CczState p;
              List.iter
                (fun env ->
                  let r = Ppm_ssa.check env p in
                  if not (Ppm_ssa.ok r) then
                    fail "S-CCZ %s / %s: allocation contract violated: %s" name bn (Ppm_ssa.describe r))
                witnesses)
            (bodies (parse src)))
        positives);
  (* S-ACCX-OPEN: a CX on the Toffoli's target right after it merges the window's closing
     Q(Z_t) away in P4, so S-ACCX does not fire and the Toffoli is seven |T>; TofAutoOpen lays
     one |AutoCCZ> and gives Q(-Z_t) back to the run.  Both meet the allocation contract. *)
  let open_body =
    List.assoc "program"
      (bodies (Progc.elaborate (Prog.parse_file (header ^ "program[q: 4]:\n  CCX(0, 1, 2)\n  CX(2, 3)\n"))))
  in
  let with_tof f k =
    Pass_select.tof_form := f;
    Fun.protect ~finally:(fun () -> Pass_select.tof_form := Pass_select.TofOff) k
  in
  let opens = ref 0 in
  List.iter
    (fun (f, body, autos, ts, what) ->
      with_tof f (fun () ->
          let p = Passes.to_ppm body in
          if preps Qppm_ast.AutoCczState p <> autos || preps Qppm_ast.TState p <> ts then
            fail "%s: want %d |AutoCCZ> and %d |T>, got %d and %d" what autos ts
              (preps Qppm_ast.AutoCczState p) (preps Qppm_ast.TState p);
          if f = Pass_select.TofAutoOpen then opens := !opens + autos;
          List.iter
            (fun env ->
              let r = Ppm_ssa.check env p in
              if not (Ppm_ssa.ok r) then fail "%s: allocation contract violated: %s" what (Ppm_ssa.describe r))
            witnesses))
    [
      (Pass_select.TofAuto, tbody, 1, 0, "S-ACCX on a closed window");
      (Pass_select.TofAuto, open_body, 0, 7, "S-ACCX on an open window");
      (Pass_select.TofAutoOpen, tbody, 1, 0, "S-ACCX-OPEN on a closed window");
      (Pass_select.TofAutoOpen, open_body, 1, 0, "S-ACCX-OPEN on an open window");
    ];
  List.iter
    (fun (f, body, cczs, ts, what) ->
      with_tof f (fun () ->
          let p = Passes.to_ppm body in
          if preps Qppm_ast.CczState p <> cczs || preps Qppm_ast.TState p <> ts then
            fail "%s: want %d |CCZ> and %d |T>, got %d and %d" what cczs ts (preps Qppm_ast.CczState p)
              (preps Qppm_ast.TState p);
          if f = Pass_select.TofPlainOpen then opens := !opens + cczs;
          List.iter
            (fun env ->
              let r = Ppm_ssa.check env p in
              if not (Ppm_ssa.ok r) then fail "%s: allocation contract violated: %s" what (Ppm_ssa.describe r))
            witnesses))
    [
      (Pass_select.TofPlain, open_body, 0, 7, "S-CCX on an open window");
      (Pass_select.TofPlainOpen, tbody, 1, 0, "S-CCX-OPEN on a closed window");
      (Pass_select.TofPlainOpen, open_body, 1, 0, "S-CCX-OPEN on an open window");
    ];
  (* A unit given by its path: the source is the path itself, its stages are named beside it,
     and it compiles as a unit of the table does (the artifact carries the `noise` block). *)
  let found = Corpus.find "some/dir/Unit.prog" in
  if found.source <> "some/dir/Unit.prog" || found.stages <> "some/dir/Unit" then
    fail "a source given by its path must have its stages beside it";
  List.iter
    (fun (name, (program : Corpus.program)) ->
      if Corpus.find name <> program || Corpus.find program.source <> program then
        fail "%s: its name and the path of its source must give the same program" name)
    Corpus.programs;
  (match Corpus.find "Shoor" with
  | _ -> fail "a name that is not in the table must be refused"
  | exception Prog.Perr _ -> ());
  let tmp = Filename.temp_file "unit_by_path" ".prog" in
  let oc = open_out_bin tmp in
  output_string oc (header ^ "program[q: 3]:\n  CCX(0, 1, 2)\n");
  close_out oc;
  let by_path = Fun.protect ~finally:(fun () -> Sys.remove tmp) (fun () -> Progc.compile_unit tmp) in
  if List.length (Prog.split_on "\nnoise " by_path) <> 2 then
    fail "a source compiled by its path must carry one `noise` block, as a unit of the table does";
  Printf.printf
    "pass pipeline: %d bodies compiled; %d allocation checks; %d P1 negative controls refused; S-CCZ: %d \
     |CCZ> templates allocated; S-ACCX-OPEN and S-CCX-OPEN: %d open-rule windows; a unit by its path\n"
    !agree !ssa
    (List.length negatives + List.length outside_registers)
    !cczs !opens
