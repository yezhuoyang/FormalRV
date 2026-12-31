(* Transversal logical gates (docs/design/TRANSVERSAL_GATES.md): which codes admit a
   two-block transversal gate (`Sysc_transversal.admits`), and the `.qec` statement's text.

   Checked: transversal CX is admitted on the rotated surface code at d = 3 and 5 and on the Steane
   code, CZ on the Steane code (self-dual); refused are CZ on the surface code, CX on the
   five-qubit code (not CSS), CX on a code with a negated check, CX on a code whose X̄ is declared
   wrongly, and a single-block gate (not yet supported).  The statement parses, prints back the same
   text, and counts in the file's count line only when present. *)
open Formalrv_compile

let checked = ref 0

let check name ok =
  if not ok then failwith ("transversal gates: " ^ name);
  incr checked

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
  let negated =
    {
      s3 with
      Code.name = "Negated";
      stabs = (match s3.Code.stabs with o :: rest -> { o with Code.negative = true } :: rest | [] -> []);
    }
  in
  (match Sysc_transversal.admits negated "CX" with
  | Error m ->
      check "a negated check is named in the refusal"
        (String.length m > 0
        &&
        try
          ignore (Str.search_forward (Str.regexp_string "checks") m 0);
          true
        with Not_found -> false)
  | Ok () -> check "no CX on a code with a negated check" false);
  let wrong = { s3 with Code.name = "WrongLogical"; log_x = s3.Code.log_z } in
  check "no CX on a code whose X̄ is declared as a Z string" (not (admitted wrong "CX"));
  check "a single-block gate is not yet admitted" (not (admitted s3 "H"));
  (* single-block gates, declared by the code, and CZ through H̄ (stage 2) *)
  let rot d sign =
    Array.init (d * d) (fun q ->
        let r = q / d and c = q mod d in
        if sign > 0 then (c * d) + (d - 1 - r) else ((d - 1 - c) * d) + r)
  in
  let declare (code : Code.block) name ops relabel =
    {
      code with
      Code.name = code.Code.name ^ "+" ^ name;
      tgates = [ { Code.tname = name; tops = ops; trelabel = relabel } ];
    }
  in
  let h_all d = List.init (d * d) (fun q -> ("H", [ q ])) in
  List.iter
    (fun d ->
      let s = Code.with_builtin_tgates (Code.rotated_surface d) in
      check
        (Printf.sprintf "the built-in H̄ of the surface code, d = %d: H on every qubit, then the π/2 rotation"
           d)
        (admitted s "H");
      check
        (Printf.sprintf "CZ on the surface code through H̄, d = %d" d)
        (match Sysc_transversal.realise s "CZ" with Ok (Sysc_transversal.Via_h _) -> true | _ -> false);
      let base = Code.rotated_surface d in
      check
        (Printf.sprintf "the -π/2 rotation is an H̄ too, d = %d" d)
        (admitted (declare base "H" (h_all d) (Some (rot d (-1)))) "H");
      let tr = Array.init (d * d) (fun q -> (q mod d * d) + (q / d)) in
      check
        (Printf.sprintf "not the transpose, d = %d" d)
        (not (admitted (declare base "H" (h_all d) (Some tr)) "H"));
      check
        (Printf.sprintf "not H without a move, d = %d" d)
        (not (admitted (declare base "H" (h_all d) None) "H"));
      (* the data-only diagonal fold is no S of the rotated code: its S is the mid-round fold *)
      let fold =
        List.concat
          (List.init d (fun r ->
               List.concat
                 (List.init d (fun c ->
                      if r = c then [ ((if r mod 2 = 0 then "S" else "Sdg"), [ (r * d) + c ]) ]
                      else if r < c then [ ("CZ", [ (r * d) + c; (c * d) + r ]) ]
                      else []))))
      in
      check
        (Printf.sprintf "the data-only diagonal fold is refused as S, d = %d" d)
        (not (admitted (declare base "S" fold None) "S")))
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
  let stmt =
    Qec_ast.Transversal
      {
        tgate = "CX";
        tblocks =
          [
            Qec_ast.block_factor "LogicData" (Gexpr.Add (Gexpr.Var "rv_database", Gexpr.Var "a"));
            Qec_ast.block_factor "LogicData"
              (Gexpr.Add (Gexpr.Add (Gexpr.Var "rv_database", Gexpr.Var "b"), Gexpr.Lit 1));
          ];
      }
  in
  check "the statement prints as written" (Qec_print.stmt_lines "LogicData" stmt = [ line ]);
  let counts = Qec_print.count Qec_print.counts_zero (Qec_ast.Stmt stmt) in
  check "it counts as a transversal gate" (counts.Qec_print.transversals = 1);
  let contains s sub =
    try
      ignore (Str.search_forward (Str.regexp_string sub) s 0);
      true
    with Not_found -> false
  in
  check "the count line names it when present" (contains (Qec_print.counts_pretty counts) "transversals: 1");
  check "the count line is as before without one"
    (not (contains (Qec_print.counts_pretty Qec_print.counts_zero) "transversals"));
  (* the `transversal-gates` lowering (R1): a fused CX between two data blocks *)
  let source =
    "program[q: 2, c: 4]:\n\
    \  prepare |Y+> -> anc[0+0]\n\
    \  measure Z q[0] X q[1] Z anc[0+0] -> m[0]\n\
    \  measure X anc[0+0] -> m[1]\n\
    \  when m[0]:\n\
    \    frame Z q[0] X q[1]\n\
    \  when m[1]:\n\
    \    frame Z q[0] X q[1]\n\
    \  prepare |Y+> -> anc[0+1]\n\
    \  measure Z q[0] Z anc[0+1] -> m[2]\n\
    \  measure X anc[0+1] -> m[3]\n\
    \  when m[2]:\n\
    \    frame Z q[0]\n\
    \  when m[3]:\n\
    \    frame Z q[0]\n\
    \  frame Z q[0]\n\
    \  prepare |Y+> -> anc[0+2]\n\
    \  measure X q[1] Z anc[0+2] -> m[4]\n\
    \  measure X anc[0+2] -> m[5]\n\
    \  when m[4]:\n\
    \    frame X q[1]\n\
    \  when m[5]:\n\
    \    frame X q[1]\n\
    \  frame X q[1]\n\
    \  measure Z q[0] -> c[2+0]\n\
    \  measure Z q[1] -> c[2+1]\n\n\
     spec program:\n\
    \  resource   { meas: 8, frame: 8, magicT: 0, synthEps: 0, bound: upper }\n"
  in
  let lower ?(code = Code.rotated_surface 3) on =
    Optional_passes.fuse_cx.cell := true;
    Optional_passes.transversal_gates.cell := on;
    Sysc_transversal.reset ();
    let input = Qppm_parse.parse_file source in
    let lowering = Qec_lowering.lowering_of ~layout:None in
    let text = Qec_print.render (Qec_lowering.compile_with lowering code input).Rules1.file in
    Optional_passes.fuse_cx.cell := false;
    Optional_passes.transversal_gates.cell := false;
    (lowering, text)
  in
  let count sub text =
    let rec go i n =
      match Str.search_forward (Str.regexp_string sub) text i with
      | j -> go (j + 1) (n + 1)
      | exception Not_found -> n
    in
    go 0 0
  in
  let lowering, on = lower true in
  check "the option is lowered by R1, which alone implements it" (lowering <> Qec_lowering.Chain);
  check "with the option the CX is one transversal statement"
    (count "transversal CX LogicData[0] LogicData[1]" on = 1);
  check "then one round of each block, and one after each readout's coupling"
    (count "extract LogicData[0][0] rounds=1" on = 2 && count "extract LogicData[1][0] rounds=1" on = 2);
  check "each decoded"
    (count "decode rounds=1 syndrome[0,8)" on = 1 && count "decode rounds=1 syndrome[8,16)" on = 1);
  check "no merge is left: the two Z measurements are a |0> port each, CX into it and its readout"
    (count " = merge " on = 0
    && count "prepare |0> -> LogicalAncilla" on = 2
    && count "transversal CX LogicData[0] LogicalAncilla" on = 1
    && count "transversal CX LogicData[1] LogicalAncilla" on = 1);
  let _, off = lower false in
  check "without the option the CX is lattice surgery"
    (count "transversal" off = 0 && count " = merge " off = 4);
  let s3 = Code.rotated_surface 3 in
  let negated =
    {
      s3 with
      Code.name = "Negated";
      stabs = (match s3.Code.stabs with o :: rest -> { o with Code.negative = true } :: rest | [] -> []);
    }
  in
  let _, refused = lower ~code:negated true in
  check "a code without the certificate keeps the surgery"
    (count "transversal" refused = 0 && count " = merge " refused = 4);
  (* a fused CZ: transversal CZ through H̄ on the surface code, the target's three rounds after it *)
  let cz_source =
    "program[q: 2, c: 4]:\n\
    \  prepare |Y+> -> anc[0+0]\n\
    \  measure Z q[0] Z anc[0+0] -> m[0]\n\
    \  measure X anc[0+0] -> m[1]\n\
    \  when m[0]:\n\
    \    frame Z q[0]\n\
    \  when m[1]:\n\
    \    frame Z q[0]\n\
    \  frame Z q[0]\n\
    \  prepare |Y+> -> anc[0+1]\n\
    \  measure Z q[1] Z anc[0+1] -> m[2]\n\
    \  measure X anc[0+1] -> m[3]\n\
    \  when m[2]:\n\
    \    frame Z q[1]\n\
    \  when m[3]:\n\
    \    frame Z q[1]\n\
    \  frame Z q[1]\n\
    \  prepare |Y+> -> anc[0+2]\n\
    \  measure Z q[0] Z q[1] Z anc[0+2] -> m[4]\n\
    \  measure X anc[0+2] -> m[5]\n\
    \  when m[4]:\n\
    \    frame Z q[0] Z q[1]\n\
    \  when m[5]:\n\
    \    frame Z q[0] Z q[1]\n\
    \  measure Z q[0] -> c[2+0]\n\
    \  measure Z q[1] -> c[2+1]\n\n\
     spec program:\n\
    \  resource   { meas: 8, frame: 8, magicT: 0, synthEps: 0, bound: upper }\n"
  in
  let lower_cz ?(code = Code.rotated_surface 3) on =
    Optional_passes.fuse_cz.cell := true;
    Optional_passes.transversal_gates.cell := on;
    Sysc_transversal.reset ();
    let code = if on then Code.with_builtin_tgates code else code in
    let text =
      Qec_print.render
        (Qec_lowering.compile_with
           (Qec_lowering.lowering_of ~layout:None)
           code (Qppm_parse.parse_file cz_source))
          .Rules1.file
    in
    Optional_passes.fuse_cz.cell := false;
    Optional_passes.transversal_gates.cell := false;
    text
  in
  let cz = lower_cz true in
  check "a fused CZ is one transversal CZ, never a transversal CX"
    (count "transversal CZ LogicData[0] LogicData[1]" cz = 1
    && count "transversal CX LogicData[0] LogicData[1]" cz = 0);
  check "one round of the control, three of the target (H̄, CX, H̄⁻¹), then the readouts' rounds"
    (count "extract LogicData[0][0] rounds=1" cz = 2 && count "extract LogicData[1][0] rounds=3" cz = 1);
  check "the code declares its H̄ in the output" (count "    gate H layer H[0] H[1]" cz = 1);
  check "without the option the CZ is lattice surgery" (count "transversal" (lower_cz false) = 0);
  (* XCX (stage 3): H̄ on the control, CX, H̄⁻¹; CZ carries H̄ on the target *)
  List.iter
    (fun d ->
      let s = Code.with_builtin_tgates (Code.rotated_surface d) in
      check
        (Printf.sprintf "XCX on the surface code through H̄ on the control, d = %d" d)
        (match Sysc_transversal.realise s "XCX" with
        | Ok (Sysc_transversal.Via_h (0, _)) -> true
        | _ -> false);
      check
        (Printf.sprintf "CZ carries H̄ on the target, d = %d" d)
        (match Sysc_transversal.realise s "CZ" with Ok (Sysc_transversal.Via_h (1, _)) -> true | _ -> false))
    [ 3; 5 ];
  check "no XCX without a declared H̄" (not (admitted (Code.rotated_surface 3) "XCX"));
  check "Steane's XCX through its H on every qubit"
    (match
       Sysc_transversal.realise (declare Code.steane "H" (List.init 7 (fun q -> ("H", [ q ]))) None) "XCX"
     with
    | Ok (Sysc_transversal.Via_h (0, _)) -> true
    | _ -> false);
  check "no XCX through an identity declared as H̄ (the claims are not CX's)"
    (not (admitted (declare Code.steane "H" [] None) "XCX"));
  let tr3 = Array.init 9 (fun q -> (q mod 3 * 3) + (q / 3)) in
  check "no XCX through the transpose"
    (not (admitted (declare (Code.rotated_surface 3) "H" (h_all 3) (Some tr3)) "XCX"));
  (* a LogicalAncilla block: the statement moves with the block's alloc (shift_lanc) *)
  let lanc = Qec_ast.block_factor ~depth:1 "LogicalAncilla" (Gexpr.Lit 2) in
  let tv =
    Qec_ast.Transversal { tgate = "CX"; tblocks = [ Qec_ast.block_factor "LogicData" (Gexpr.Lit 0); lanc ] }
  in
  check "a LogicalAncilla block prints as its address"
    (Qec_print.stmt_lines "LogicData" tv = [ "transversal CX LogicData[0] LogicalAncilla[2]" ]);
  check "a block bound inside the shifted body moves; the data block stays"
    (match Qec_shift.shift_lanc (Gexpr.Var "b") 0 (Qec_ast.Stmt tv) with
    | Qec_ast.Stmt (Qec_ast.Transversal { tblocks = [ d; l ]; _ }) ->
        Gexpr.fold d.Qec_ast.patch = Gexpr.Lit 0
        && Gexpr.fold l.Qec_ast.patch = Gexpr.fold (Gexpr.Add (Gexpr.Var "b", Gexpr.Lit 2))
    | _ -> false);
  check "a block bound outside the shifted body stays"
    (Qec_shift.shift_lanc (Gexpr.Var "b") 1 (Qec_ast.Stmt tv) = Qec_ast.Stmt tv);
  (* The CCZ-state protocol through transversal gates (Transversal_rules.transversal_ccz), on all 8 outcome
     branches, as a statevector on the logical qubits: data a b c (0-2) with references (3-5), the
     CCZ state on x y z (6-8).  Each port: CX(a -> x) (XCX(t, z) for the Toffoli target), Z readout;
     then the corrections of the surgery protocol. *)
  let dim = 512 in
  let bit i q = (i lsr q) land 1 = 1 in
  let map f v = Array.init dim (fun i -> f v i) in
  let cx c t v = map (fun v i -> if bit i c then v.(i lxor (1 lsl t)) else v.(i)) v in
  let cz a b v = map (fun v i -> if bit i a && bit i b then -.v.(i) else v.(i)) v in
  let zq q v = map (fun v i -> if bit i q then -.v.(i) else v.(i)) v in
  let xq q v = map (fun v i -> v.(i lxor (1 lsl q))) v in
  let h q v =
    let r = sqrt 0.5 in
    map
      (fun v i ->
        let j = i lxor (1 lsl q) in
        if bit i q then r *. (v.(j) -. v.(i)) else r *. (v.(i) +. v.(j)))
      v
  in
  let ccz a b c v = map (fun v i -> if bit i a && bit i b && bit i c then -.v.(i) else v.(i)) v in
  let project q m v = map (fun v i -> if bit i q = m then v.(i) else 0.) v in
  let choi = Array.init dim (fun i -> if i lsr 6 = 0 && i land 7 = (i lsr 3) land 7 then 1. else 0.) in
  let magic = ccz 6 7 8 (h 8 (h 7 (h 6 choi))) in
  let same a b =
    let dot = ref 0. and na = ref 0. and nb = ref 0. in
    Array.iteri
      (fun i x ->
        dot := !dot +. (x *. b.(i));
        na := !na +. (x *. x);
        nb := !nb +. (b.(i) *. b.(i)))
      a;
    !na > 1e-12 && abs_float (abs_float !dot -. sqrt (!na *. !nb)) < 1e-9
  in
  let if_ b f v = if b then f v else v in
  let protocol ?(drop_frame = false) toffoli =
    List.for_all
      (fun m ->
        let ma = m land 1 = 1 and mb = m land 2 = 2 and mc = m land 4 = 4 in
        let couple_t v = if toffoli then h 2 (cx 2 8 (h 2 v)) else cx 2 8 v in
        let got =
          magic |> cx 0 6 |> cx 1 7 |> couple_t |> project 6 ma |> project 7 mb |> project 8 mc
          |> if_ ma (if toffoli then cx 1 2 else cz 1 2)
          |> if_ mb (if toffoli then cx 0 2 else cz 0 2)
          |> if_ mc (cz 0 1)
          |> if_ (ma && mb && not drop_frame) (if toffoli then xq 2 else zq 2)
          |> if_ (ma && mc) (zq 1)
          |> if_ (mb && mc) (zq 0)
        in
        let base = Array.init dim (fun i -> if i lsr 6 = m then choi.(i land 63) else 0.) in
        let ideal = if toffoli then h 2 (ccz 0 1 2 (h 2 base)) else ccz 0 1 2 base in
        same got ideal)
      (List.init 8 Fun.id)
  in
  check "CCZ through transversal CX and Z readouts equals CCZ on every branch" (protocol false);
  check "Toffoli with XCX on its target equals CCX on every branch" (protocol true);
  check "and without the frame Z_c^(ma mb) it does not" (not (protocol ~drop_frame:true false));
  (* the lowering: R1 with fuse-ccz / fuse-toffoli and transversal-gates *)
  let rec stmts = function
    | Qec_ast.Stmt s -> [ s ]
    | Qec_ast.Seq (a, b) -> stmts a @ stmts b
    | Qec_ast.Guard (_, p) | Qec_ast.ForRange (_, _, _, p) -> stmts p
    | _ -> []
  in
  let tv_gates p =
    List.sort compare
      (List.filter_map
         (function
           | Qec_ast.Transversal x ->
               Some
                 (x.tgate ^ " " ^ String.concat " " (List.map (fun (f : Qec_ast.lfactor) -> f.lfam) x.tblocks))
           | _ -> None)
         (stmts p))
  in
  let lower_r1 flags on src =
    List.iter (fun f -> f := true) flags;
    Optional_passes.transversal_gates.cell := on;
    Sysc_transversal.reset ();
    let qec, _, _ =
      Statement_lowering.lower_in
        (Lowering_context.ctx_of_code (Code.with_builtin_tgates (Code.rotated_surface 3)))
        [] [] 0 src
    in
    List.iter (fun f -> f := false) flags;
    Optional_passes.transversal_gates.cell := false;
    qec
  in
  let ccz_src, _, _ =
    Ppmc.rots_to_ppm_from (Gexpr.Lit 0) (Gexpr.Lit 0)
      (Ppmc.ccz_rots_sym (Gexpr.Lit 0) (Gexpr.Lit 1) (Gexpr.Lit 2))
  in
  let q = lower_r1 [ Fused_ccz.fuse_ccz_enabled ] true ccz_src in
  let count f p = List.length (List.filter f (stmts p)) in
  check "the CCZ core: three ports by transversal CX, three CZ corrections by transversal CZ"
    (tv_gates q
    = [
        "CX LogicData LogicalAncilla";
        "CX LogicData LogicalAncilla";
        "CX LogicData LogicalAncilla";
        "CZ LogicData LogicData";
        "CZ LogicData LogicData";
        "CZ LogicData LogicData";
      ]);
  check "each port read out in Z, no merge"
    (count
       (function
         | Qec_ast.MeasLogical (f, _) -> f.Qec_ast.lfam = "LogicalAncilla" && f.Qec_ast.lkind = Qppm_ast.Z
         | _ -> false)
       q
     = 3
    && count (function Qec_ast.MergeOp _ -> true | _ -> false) q = 0);
  check "one CCZ state" (count (function Qec_ast.Magic (Qec_ast.MCczState, _, _) -> true | _ -> false) q = 1);
  check "without the option the CCZ core is surgery"
    (tv_gates (lower_r1 [ Fused_ccz.fuse_ccz_enabled ] false ccz_src) = []);
  let tof =
    lower_r1
      [ Fused_toffoli.fuse_toffoli_enabled; Measurement_lowering.dead_port_read ]
      true
      (Passes.to_ppm (Prog.CCCX (Gexpr.Lit 0, Gexpr.Lit 1, Gexpr.Lit 2)))
  in
  check "the Toffoli: XCX on its target port, CX on the others, CX and CZ corrections"
    (tv_gates tof
    = [
        "CX LogicData LogicData";
        "CX LogicData LogicData";
        "CX LogicData LogicalAncilla";
        "CX LogicData LogicalAncilla";
        "CZ LogicData LogicData";
        "XCX LogicData LogicalAncilla";
      ]);
  (* The port coupling (Transversal_rules.transversal_port_window), state-independent: on a random real state
     of a (qubit 0), a reference (1) and the port x (2), for every pair of outcomes m, s, the surgery
     pair M(P_a Z_x) -> m, M(X_x) -> s and the frame P_a^s leave on a and the reference what U, then
     M(Z_x) -> m leaves (U = CX(a -> x) for P = Z, XCX(a, x) = H_a CX(a -> x) H_a for P = X), up to
     a global factor. *)
  let small = 8 in
  let map3 f v = Array.init small (fun i -> f v i) in
  let cx3 c t v = map3 (fun v i -> if bit i c then v.(i lxor (1 lsl t)) else v.(i)) v in
  let h3 q v =
    let r = sqrt 0.5 in
    map3
      (fun v i ->
        let j = i lxor (1 lsl q) in
        if bit i q then r *. (v.(j) -. v.(i)) else r *. (v.(i) +. v.(j)))
      v
  in
  let z3 q v = map3 (fun v i -> if bit i q then -.v.(i) else v.(i)) v in
  let x3 q v = map3 (fun v i -> v.(i lxor (1 lsl q))) v in
  let x_basis q v = h3 q v in
  (* x in basis state [k]: the 4 amplitudes of a and the reference *)
  let reduce v k = Array.init 4 (fun j -> v.(j lor ((if k then 1 else 0) lsl 2))) in
  let z2 v = Array.mapi (fun j x -> if j land 1 = 1 then -.x else x) v in
  let x2 v = Array.init 4 (fun j -> v.(j lxor 1)) in
  let same4 a b =
    let dot = ref 0. and na = ref 0. and nb = ref 0. in
    Array.iteri
      (fun i x ->
        dot := !dot +. (x *. b.(i));
        na := !na +. (x *. x);
        nb := !nb +. (b.(i) *. b.(i)))
      a;
    (!na < 1e-18 && !nb < 1e-18) || (!na > 1e-18 && abs_float (abs_float !dot -. sqrt (!na *. !nb)) < 1e-9)
  in
  Random.init 2026;
  let coupling_holds ?(drop_frame = false) ~x_axis () =
    List.for_all
      (fun _ ->
        let psi = Array.init small (fun _ -> Random.float 2. -. 1.) in
        let pa v = if x_axis then x3 0 v else z3 0 v in
        List.for_all
          (fun (m, sv) ->
            let pv = z3 2 (pa psi) in
            let projected = Array.mapi (fun i x -> 0.5 *. (x +. if m then -.pv.(i) else pv.(i))) psi in
            let surg = reduce (x_basis 2 projected) sv in
            let surg = if sv && not drop_frame then if x_axis then x2 surg else z2 surg else surg in
            let u v = if x_axis then h3 0 (cx3 0 2 (h3 0 v)) else cx3 0 2 v in
            same4 surg (reduce (u psi) m))
          [ (false, false); (false, true); (true, false); (true, true) ])
      (List.init 20 Fun.id)
  in
  check "a Z port coupling is CX into the port and its Z readout, on every outcome"
    (coupling_holds ~x_axis:false ());
  check "an X port coupling is XCX and the Z readout" (coupling_holds ~x_axis:true ());
  check "and without the frame P_a^s it is not" (not (coupling_holds ~drop_frame:true ~x_axis:false ()));
  (* a fused CX pair: one transversal CX per target *)
  let pair =
    lower_r1
      [ Fused_two_qubit.fuse_cx_pair_enabled ]
      true
      (Passes.to_ppm (Prog.CSeq (Prog.CCXg (Gexpr.Lit 0, Gexpr.Lit 1), Prog.CCXg (Gexpr.Lit 0, Gexpr.Lit 2))))
  in
  check "a fused CX pair is one transversal CX per target"
    (tv_gates pair = [ "CX LogicData LogicData"; "CX LogicData LogicData" ]
    && count (function Qec_ast.MergeOp _ -> true | _ -> false) pair = 0);
  (* the window in R1: quarter rotations and a T injection, as ppmc emits them *)
  let rot kind e neg =
    {
      Qppm_ast.rneg = neg;
      rexp = Gexpr.Lit e;
      raxis = [ { Qppm_ast.qubit = Gexpr.Lit 0; kind; reg = Qppm_ast.Q; sel = None } ];
    }
  in
  let lowered rots =
    let src, _, _ = Ppmc.rots_to_ppm_from (Gexpr.Lit 0) (Gexpr.Lit 0) rots in
    lower_r1 [] true src
  in
  let merges p = count (function Qec_ast.MergeOp _ -> true | _ -> false) p in
  let zq = lowered [ rot Qppm_ast.Z 2 false ] in
  check "a Z quarter rotation: CX into its |Y+> port, the port's Z readout, no merge"
    (tv_gates zq = [ "CX LogicData LogicalAncilla" ] && merges zq = 0);
  let xq = lowered [ rot Qppm_ast.X 2 true ] in
  check "a negative X quarter rotation: XCX, no merge"
    (tv_gates xq = [ "XCX LogicData LogicalAncilla" ] && merges xq = 0);
  let t = lowered [ rot Qppm_ast.Z 3 false ] in
  check "a T injection and its S correction: two port couplings, no merge"
    (tv_gates t = [ "CX LogicData LogicalAncilla"; "CX LogicData LogicalAncilla" ] && merges t = 0);
  let yq = lowered [ rot Qppm_ast.Y 2 false ] in
  check "a Y quarter rotation keeps its surgery (no transversal S)" (tv_gates yq = [] && merges yq > 0);
  check "without the option a quarter rotation is surgery"
    (let src, _, _ = Ppmc.rots_to_ppm_from (Gexpr.Lit 0) (Gexpr.Lit 0) [ rot Qppm_ast.Z 2 false ] in
     tv_gates (lower_r1 [] false src) = []);
  (* `transversal-autoccz`: M(Z_f Z_x) -> r, M(X_x) -> s, Z_f^s equals CX(f -> x), M(Z_x) -> r on f and a
     spectator entangled with x (the routing pair's part), for every r and s; without the frame it does not *)
  let autoccz_pair ~frame =
    let dim = 8 in
    (* qubits f = 1, x = 2, y = 4 *)
    let module C = Complex in
    let bit v i = (i lsr v) land 1 in
    let project v value (st : C.t array) = Array.mapi (fun i a -> if bit v i = value then a else C.zero) st in
    let parity_project u v value (st : C.t array) =
      Array.mapi (fun i a -> if bit u i lxor bit v i = value then a else C.zero) st
    in
    let hadamard v (st : C.t array) =
      let r = { C.re = sqrt 0.5; im = 0. } in
      Array.init dim (fun i ->
          let j = i lxor (1 lsl v) in
          let a, b = if bit v i = 0 then (st.(i), st.(j)) else (st.(j), C.neg st.(i)) in
          C.mul r (C.add a b))
    in
    let z v (st : C.t array) = Array.mapi (fun i a -> if bit v i = 1 then C.neg a else a) st in
    let cx c t (st : C.t array) =
      Array.init dim (fun i -> if bit c i = 1 then st.(i lxor (1 lsl t)) else st.(i))
    in
    let drop_x (st : C.t array) =
      (* the amplitudes of f and y, x summed out by its fixed value *)
      Array.init 4 (fun k ->
          let i0 = k land 1 lor ((k lsr 1) lsl 2) in
          C.add st.(i0) st.(i0 lor 2))
    in
    let close (a : C.t array) (b : C.t array) =
      let nrm v = sqrt (Array.fold_left (fun m x -> m +. C.norm2 x) 0. v) in
      let na = nrm a and nb = nrm b in
      if na < 1e-9 || nb < 1e-9 then na < 1e-9 && nb < 1e-9
      else
        let ip = Array.fold_left C.add C.zero (Array.map2 (fun x y -> C.mul (C.conj x) y) a b) in
        Float.abs ((C.norm ip /. (na *. nb)) -. 1.) < 1e-9
    in
    (* a state of f, x, y with x and y entangled *)
    let st0 =
      Array.init dim (fun i ->
          { C.re = float_of_int (((i * 7) + 3) mod 11) -. 5.; im = float_of_int (((i * 5) + 1) mod 7) -. 3. })
    in
    List.for_all
      (fun r ->
        (* the transversal form: U then Z_x = r *)
        let b = drop_x (project 1 r (cx 0 1 st0)) in
        List.for_all
          (fun s ->
            (* the surgery form: M(Z_f Z_x) = r, M(X_x) = s (H, Z_x = s, H), then Z_f^s *)
            let a = parity_project 0 1 r st0 in
            let a = project 1 s (hadamard 1 a) in
            let a = if frame && s = 1 then z 0 a else a in
            close (drop_x a) b)
          [ 0; 1 ])
      [ 0; 1 ]
  in
  check "AutoCCZ pair: U and a Z readout equals the surgery pair and its frame, spectator included"
    (autoccz_pair ~frame:true);
  check "and without the frame it does not" (not (autoccz_pair ~frame:false));
  let autoccz_src =
    let open Qppm_ast in
    let q k i = { reg = Q; kind = k; qubit = Gexpr.Lit i; sel = None }
    and a k i = { reg = Anc; kind = k; qubit = Gexpr.Lit i; sel = None } in
    let m i = { creg = M; cidx = Gexpr.Lit i } in
    seq_all
      [
        PrepMagic (AutoCczState, Gexpr.Lit 0);
        MeasP ([ q Z 0; a Z 0 ], m 0);
        MeasP ([ q Z 1; a Z 1 ], m 1);
        MeasP ([ q X 2; a Z 2 ], m 2);
        MeasP ([ a X 0 ], m 3);
        MeasP ([ a X 1 ], m 4);
        MeasP ([ a X 2 ], m 5);
        Cond (m 0, FrameP [ q Z 1 ]);
        Cond (m 3, FrameP [ q Z 0 ]);
        Cond (m 4, FrameP [ q Z 1 ]);
        Cond (m 5, FrameP [ q X 2 ]);
      ]
  in
  let auto_on = lower_r1 [ Optional_passes.transversal_autoccz.cell ] true autoccz_src in
  check "an AutoCCZ consumption: three transversal couplings, no merge"
    (tv_gates auto_on
     = [ "CX LogicData LogicalAncilla"; "CX LogicData LogicalAncilla"; "XCX LogicData LogicalAncilla" ]
    && count (function Qec_ast.MergeOp _ -> true | _ -> false) auto_on = 0);
  check "without the option it is surgery" (tv_gates (lower_r1 [] true autoccz_src) = []);
  (* `transversal-ghz`, on a state vector: the protocol of Transversal_rules.lower_fanout_ghz with two members equals
     CX(c -> t_0) CX(c -> t_1) on every outcome, and without the prefix frame or the Z frame it does not *)
  let ghz_fanout ~x_frames ~z_frame =
    (* bits: c 0; t0 1; t1 2; g0 3; g1 4; p0 5; p1 6 *)
    let dim = 128 in
    let module C = Complex in
    let bit v i = (i lsr v) land 1 in
    let cx a b st = Array.init dim (fun i -> if bit a i = 1 then st.(i lxor (1 lsl b)) else st.(i)) in
    let x v st = Array.init dim (fun i -> st.(i lxor (1 lsl v))) in
    let z v st = Array.mapi (fun i a -> if bit v i = 1 then C.neg a else a) st in
    let h v st =
      let r = { C.re = sqrt 0.5; im = 0. } in
      Array.init dim (fun i ->
          let j = i lxor (1 lsl v) in
          let a, b = if bit v i = 0 then (st.(i), st.(j)) else (st.(j), C.neg st.(i)) in
          C.mul r (C.add a b))
    in
    let project v value st = Array.mapi (fun i a -> if bit v i = value then a else C.zero) st in
    let close a b =
      let nrm w = sqrt (Array.fold_left (fun m y -> m +. C.norm2 y) 0. w) in
      let na = nrm a and nb = nrm b in
      na > 1e-9 && nb > 1e-9
      &&
      let ip = Array.fold_left C.add C.zero (Array.map2 (fun y w -> C.mul (C.conj y) w) a b) in
      Float.abs ((C.norm ip /. (na *. nb)) -. 1.) < 1e-9
    in
    (* c, t0, t1 hold a generic state; the rest |0> *)
    let st0 =
      Array.init dim (fun i ->
          if i land 0b1111000 <> 0 then C.zero
          else
            {
              C.re = float_of_int (((i * 7) + 3) mod 11) -. 5.;
              im = float_of_int (((i * 5) + 1) mod 7) -. 3.;
            })
    in
    let want = cx 0 2 (cx 0 1 st0) in
    let reduced st =
      (* the amplitudes on c, t0, t1 once the helpers are fixed *)
      let k = ref (-1) in
      Array.iteri (fun i a -> if !k < 0 && C.norm a > 1e-12 then k := i land 0b1111000) st;
      Array.init 8 (fun i -> st.(i lor !k))
    in
    let outcomes = [ 0; 1 ] in
    List.for_all
      (fun a0 ->
        List.for_all
          (fun a1 ->
            List.for_all
              (fun b0 ->
                List.for_all
                  (fun b1 ->
                    let s = h 4 (h 3 st0) in
                    let s = project 5 a0 (cx 3 5 (cx 0 5 s)) in
                    let s = project 6 a1 (cx 4 6 (cx 3 6 s)) in
                    let s = cx 4 2 (cx 3 1 s) in
                    let s = if x_frames && a0 = 1 then x 1 s else s in
                    let s = if x_frames && (a0 + a1) land 1 = 1 then x 2 s else s in
                    let s = project 3 b0 (h 3 s) in
                    let s = project 4 b1 (h 4 s) in
                    let s = if z_frame && (b0 + b1) land 1 = 1 then z 0 s else s in
                    close (reduced s) (Array.init 8 (fun i -> want.(i))))
                  outcomes)
              outcomes)
          outcomes)
      outcomes
  in
  check "GHZ fan-out equals the two CNOTs on every outcome" (ghz_fanout ~x_frames:true ~z_frame:true);
  check "and the prefix frames are needed" (not (ghz_fanout ~x_frames:false ~z_frame:true));
  check "and the Z frame is needed" (not (ghz_fanout ~x_frames:true ~z_frame:false));
  (* `transversal-layers`: two blocks of one gate are apart, inside the blocks only *)
  let declared_blocks () =
    let open Gexpr in
    Address_separation.reset_apart ();
    check "no block is declared at first" (not (Address_separation.has_apart ()));
    Address_separation.declare_apart (Mul (Lit 9, Var "a")) (Mul (Lit 9, Var "b")) 9;
    check "a declaration is seen" (Address_separation.has_apart ());
    let sa, _ = Linear_terms.split (Mul (Lit 9, Var "a"))
    and sb, _ = Linear_terms.split (Mul (Lit 9, Var "b")) in
    let apart = Address_separation.declared_apart in
    check "qubits of the two blocks are apart" (apart sa 0 1 sb 8 9 && apart sb 3 4 sa 0 9);
    check "a qubit past a block is not" ((not (apart sa 9 10 sb 0 1)) && not (apart sa 0 1 sb 8 10));
    check "another signature is not" (not (apart sa 0 1 "9*c" 0 1));
    Address_separation.reset_apart ();
    check "a reset forgets the blocks" ((not (apart sa 0 1 sb 0 1)) && not (Address_separation.has_apart ()))
  in
  declared_blocks ();
  Printf.printf
    "ok   transversal gates: %d checks (CX on surface d=3,5 and Steane, CZ on Steane; H̄, CZ and XCX through \
     H̄ on surface d=3,5,7; Steane S̄† and XCX; refusals; LogicalAncilla blocks; the CCZ and Toffoli protocols \
     on every branch; the port coupling on every outcome; the statement's text; the lowerings of CX, CZ, a \
     CX pair, CCZ, Toffoli, quarter rotations, a T injection and nondestructive measurements with, without \
     and refused)\n"
    !checked
