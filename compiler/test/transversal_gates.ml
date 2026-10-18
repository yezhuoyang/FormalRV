(* Transversal logical gates (docs/design/TRANSVERSAL_GATES.md), stage 1: which codes admit a
   two-block transversal gate (`Sysc_transversal.admits`), and the `.qec` statement's text.

   Checked: transversal CX is admitted on the rotated surface code at d = 3 and 5 and on the Steane
   code, CZ on the Steane code (self-dual); refused are CZ on the surface code, CX on the
   five-qubit code (not CSS), CX on a code with a negated check, CX on a code whose X̄ is declared
   wrongly, and a single-block gate (not yet supported).  The statement parses, prints back the same
   text, and counts in the file's count line only when present. *)
open Formalrv_compile

let checked = ref 0
let check name ok = if not ok then failwith ("transversal gates: " ^ name); incr checked
let admitted code gate = Sysc_transversal.admits code gate = Ok ()

let () =
  Sysc_transversal.reset ();
  let s3 = Code.rotated_surface 3 and s5 = Code.rotated_surface 5 in
  check "CX on the rotated surface code, d = 3" (admitted s3 "CX");
  check "CX on the rotated surface code, d = 5" (admitted s5 "CX");
  check "CX on the Steane code" (admitted Code.steane "CX");
  check "CZ on the Steane code (self-dual)" (admitted Code.steane "CZ");
  check "no CZ on the surface code (its X and Z structures differ)" (not (admitted s3 "CZ"));
  check "no CX on the five-qubit code (not CSS)" (not (admitted Code.five_qubit "CX"));
  let negated = { s3 with Code.name = "Negated";
    stabs = (match s3.Code.stabs with o :: rest -> { o with Code.negative = true } :: rest | [] -> []) } in
  (match Sysc_transversal.admits negated "CX" with
   | Error m -> check "a negated check is named in the refusal"
                  (String.length m > 0 && (try ignore (Str.search_forward (Str.regexp_string "checks") m 0); true with Not_found -> false))
   | Ok () -> check "no CX on a code with a negated check" false);
  let wrong = { s3 with Code.name = "WrongLogical"; log_x = s3.Code.log_z } in
  check "no CX on a code whose X̄ is declared as a Z string" (not (admitted wrong "CX"));
  check "a single-block gate is not yet admitted" (not (admitted s3 "H"));
  (* single-block gates, declared by the code, and CZ through H̄ (stage 2) *)
  let rot d sign = Array.init (d * d) (fun q -> let r = q / d and c = q mod d in
    if sign > 0 then c * d + (d - 1 - r) else (d - 1 - c) * d + r) in
  let declare (code : Code.block) name ops relabel =
    { code with Code.name = code.Code.name ^ "+" ^ name; tgates = [ { Code.tname = name; tops = ops; trelabel = relabel } ] } in
  let h_all d = List.init (d * d) (fun q -> ("H", [ q ])) in
  List.iter (fun d ->
    let s = Code.with_builtin_tgates (Code.rotated_surface d) in
    check (Printf.sprintf "the built-in H̄ of the surface code, d = %d: H on every qubit, then the π/2 rotation" d) (admitted s "H");
    check (Printf.sprintf "CZ on the surface code through H̄, d = %d" d)
      (match Sysc_transversal.realise s "CZ" with Ok (Sysc_transversal.Via_h _) -> true | _ -> false);
    let base = Code.rotated_surface d in
    check (Printf.sprintf "the -π/2 rotation is an H̄ too, d = %d" d) (admitted (declare base "H" (h_all d) (Some (rot d (-1)))) "H");
    let tr = Array.init (d * d) (fun q -> (q mod d) * d + q / d) in
    check (Printf.sprintf "not the transpose, d = %d" d) (not (admitted (declare base "H" (h_all d) (Some tr)) "H"));
    check (Printf.sprintf "not H without a move, d = %d" d) (not (admitted (declare base "H" (h_all d) None) "H"));
    (* the data-only diagonal fold is no S of the rotated code: its S is the mid-round fold *)
    let fold = List.concat (List.init d (fun r -> List.concat (List.init d (fun c ->
      if r = c then [ ((if r mod 2 = 0 then "S" else "Sdg"), [ r * d + c ]) ]
      else if r < c then [ ("CZ", [ r * d + c; c * d + r ]) ] else [])))) in
    check (Printf.sprintf "the data-only diagonal fold is refused as S, d = %d" d) (not (admitted (declare base "S" fold None) "S")))
    [ 3; 5; 7 ];
  check "no CZ on the surface code without a declared H̄" (not (admitted (Code.rotated_surface 5) "CZ"));
  check "Steane's CZ is direct" (Sysc_transversal.realise Code.steane "CZ" = Ok Sysc_transversal.Direct);
  let s7 = List.init 7 (fun q -> ("S", [ q ])) in
  check "S on every qubit of the Steane code is its S̄†" (admitted (declare Code.steane "Sdg" s7 None) "Sdg");
  check "and not its S̄ (the sign is checked)" (not (admitted (declare Code.steane "S" s7 None) "S"));
  check "an undeclared single-block gate is refused" (not (admitted Code.steane "H"));
  (* memoised by code and gate, cleared by reset *)
  check "the memo answers again" (admitted s3 "CX" && admitted s3 "CX");
  Sysc_transversal.reset ();
  check "after reset the answer is computed again" (admitted s3 "CX");
  (* the statement's text *)
  let line = "transversal CX LogicData[rv_database + a] LogicData[rv_database + b + 1]" in
  let stmt = Qec_ast.Transversal { tgate = "CX";
    tblocks = [ ("LogicData", Gexpr.Add (Gexpr.Var "rv_database", Gexpr.Var "a"))
              ; ("LogicData", Gexpr.Add (Gexpr.Add (Gexpr.Var "rv_database", Gexpr.Var "b"), Gexpr.Lit 1)) ] } in
  check "the statement prints as written" (Qec_print.stmt_lines "LogicData" stmt = [ line ]);
  let counts = Qec_print.count Qec_print.counts_zero (Qec_ast.Stmt stmt) in
  check "it counts as a transversal gate" (counts.Qec_print.transversals = 1);
  let contains s sub = try ignore (Str.search_forward (Str.regexp_string sub) s 0); true with Not_found -> false in
  check "the count line names it when present" (contains (Qec_print.counts_pretty counts) "transversals: 1");
  check "the count line is as before without one" (not (contains (Qec_print.counts_pretty Qec_print.counts_zero) "transversals"));
  (* the `transversal-gates` lowering (R1): a fused CX between two data blocks *)
  let source = "program[q: 2, c: 4]:
  prepare |Y+> -> anc[0+0]
  measure Z q[0] X q[1] Z anc[0+0] -> m[0]
  measure X anc[0+0] -> m[1]
  when m[0]:
    frame Z q[0] X q[1]
  when m[1]:
    frame Z q[0] X q[1]
  prepare |Y+> -> anc[0+1]
  measure Z q[0] Z anc[0+1] -> m[2]
  measure X anc[0+1] -> m[3]
  when m[2]:
    frame Z q[0]
  when m[3]:
    frame Z q[0]
  frame Z q[0]
  prepare |Y+> -> anc[0+2]
  measure X q[1] Z anc[0+2] -> m[4]
  measure X anc[0+2] -> m[5]
  when m[4]:
    frame X q[1]
  when m[5]:
    frame X q[1]
  frame X q[1]
  measure Z q[0] -> c[2+0]
  measure Z q[1] -> c[2+1]

spec program:
  resource   { meas: 8, frame: 8, magicT: 0, synthEps: 0, bound: upper }
" in
  let lower ?(code = Code.rotated_surface 3) on =
    Optional_passes.fuse_cx.cell := true;
    Optional_passes.transversal_gates.cell := on;
    Sysc_transversal.reset ();
    let input = Qppm_parse.parse_file source in
    let lowering = Qec_lowering.lowering_of ~layout:None in
    let text = Qec_print.render (Qec_lowering.compile_with lowering code input).Rules1.file in
    Optional_passes.fuse_cx.cell := false;
    Optional_passes.transversal_gates.cell := false;
    lowering, text in
  let count sub text =
    let rec go i n = match Str.search_forward (Str.regexp_string sub) text i with
      | j -> go (j + 1) (n + 1) | exception Not_found -> n in
    go 0 0 in
  let lowering, on = lower true in
  check "the option is lowered by R1, which alone implements it" (lowering <> Qec_lowering.Chain);
  check "with the option the CX is one transversal statement" (count "transversal CX LogicData[0] LogicData[1]" on = 1);
  check "then one round of each block" (count "extract LogicData[0][0] rounds=1" on = 1 && count "extract LogicData[1][0] rounds=1" on = 1);
  check "each decoded" (count "decode rounds=1 syndrome[0,8)" on = 1 && count "decode rounds=1 syndrome[8,16)" on = 1);
  check "no merge is left for the CX, only the two readouts" (count " = merge " on = 2);
  let _, off = lower false in
  check "without the option the CX is lattice surgery" (count "transversal" off = 0 && count " = merge " off = 4);
  let s3 = Code.rotated_surface 3 in
  let negated = { s3 with Code.name = "Negated";
    stabs = (match s3.Code.stabs with o :: rest -> { o with Code.negative = true } :: rest | [] -> []) } in
  let _, refused = lower ~code:negated true in
  check "a code without the certificate keeps the surgery" (count "transversal" refused = 0 && count " = merge " refused = 4);
  (* a fused CZ: transversal CZ through H̄ on the surface code, the target's three rounds after it *)
  let cz_source = "program[q: 2, c: 4]:
  prepare |Y+> -> anc[0+0]
  measure Z q[0] Z anc[0+0] -> m[0]
  measure X anc[0+0] -> m[1]
  when m[0]:
    frame Z q[0]
  when m[1]:
    frame Z q[0]
  frame Z q[0]
  prepare |Y+> -> anc[0+1]
  measure Z q[1] Z anc[0+1] -> m[2]
  measure X anc[0+1] -> m[3]
  when m[2]:
    frame Z q[1]
  when m[3]:
    frame Z q[1]
  frame Z q[1]
  prepare |Y+> -> anc[0+2]
  measure Z q[0] Z q[1] Z anc[0+2] -> m[4]
  measure X anc[0+2] -> m[5]
  when m[4]:
    frame Z q[0] Z q[1]
  when m[5]:
    frame Z q[0] Z q[1]
  measure Z q[0] -> c[2+0]
  measure Z q[1] -> c[2+1]

spec program:
  resource   { meas: 8, frame: 8, magicT: 0, synthEps: 0, bound: upper }
" in
  let lower_cz ?(code = Code.rotated_surface 3) on =
    Optional_passes.fuse_cz.cell := true;
    Optional_passes.transversal_gates.cell := on;
    Sysc_transversal.reset ();
    let code = if on then Code.with_builtin_tgates code else code in
    let text = Qec_print.render (Qec_lowering.compile_with (Qec_lowering.lowering_of ~layout:None) code
                                   (Qppm_parse.parse_file cz_source)).Rules1.file in
    Optional_passes.fuse_cz.cell := false;
    Optional_passes.transversal_gates.cell := false;
    text in
  let cz = lower_cz true in
  check "a fused CZ is one transversal CZ, never a transversal CX" (count "transversal CZ LogicData[0] LogicData[1]" cz = 1 && count "transversal CX" cz = 0);
  check "one round of the control, three of the target (H̄, CX, H̄⁻¹)"
    (count "extract LogicData[0][0] rounds=1" cz = 1 && count "extract LogicData[1][0] rounds=3" cz = 1);
  check "the code declares its H̄ in the output" (count "    gate H layer H[0] H[1]" cz = 1);
  check "without the option the CZ is lattice surgery" (count "transversal" (lower_cz false) = 0);
  Printf.printf "ok   transversal gates: %d checks (CX on surface d=3,5 and Steane, CZ on Steane; H̄ and CZ through H̄ on surface d=3,5,7; Steane S̄†; refusals; the statement's text; the lowering with, without and refused)\n" !checked
