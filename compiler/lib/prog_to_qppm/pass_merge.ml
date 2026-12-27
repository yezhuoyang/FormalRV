(* ────────────────────────────────────────────────────────────────────────────
   pass_merge.ml — P4, the Clifford merge:  rotation IR -> rotation IR.

   Judgement  ⊢ R ⇒M R'.  Structural rules are the skeleton's congruence
   (`Pass_ir.map_leaves`); the one leaf rule is

     [M-Run]  ⊢ Leaf ⟨rs, d⟩ ⇒M Leaf ⟨mergeCliffords d rs, d⟩

   and `mergeCliffords` is the rewrite strategy over three local laws, applied at
   depth 2 then depth 1 (never 3: that would change the T-count):

     [M-Merge]  (s,e,P)·(s,e,P)   → (s,e−1,P)          e ∈ {1,2}, closed
     [M-Cancel] (s,e,P)·(¬s,e,P)  → ε
     [M-Comm]   r·r' → r'·r       axis r, axis r' commute, decided exactly
                                  (`Ppmc.commutes_d_exact`, with the run's own
                                   distinctness facts; an undecidable pair blocks)

   Semantic contract: exact equality of the rotation product, under the run's
     distinctness facts — `QParamPPM/RotMergeSoundness.lean` proves it for the Lean
     twin of this very function.
   ──────────────────────────────────────────────────────────────────────────── *)

open Pass_dict

(* The Toffoli form `TofAndOpen` only (rule M-CxPCx), before the merge: CX(c,t) P CX(c,t), for a
   Pauli P that is a Z or an X on c or on t, is the Pauli CX P CX: Z_t becomes Z_c Z_t, X_c
   becomes X_c X_t, Z_c and X_t stay.  The three laws above leave four quarter rotations there
   (the two Q(-Z_c) merge into a frame), two of them about Z_c X_t, a product with an X letter
   beside a Z letter.  An exact equality of the rotation product: CX is its own inverse. *)
let conjugate_cx (rs : Qppm_ast.rot_sym list) : Qppm_ast.rot_sym list =
  let open Qppm_ast in
  let rec go (rs : rot_sym list) : rot_sym list =
    match rs with
    | r1 :: r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest -> (
        match r1.raxis, p.raxis with
        | [ fc; ft ], [ f ]
          when fc.kind = Z && ft.kind = X && fc.reg = Q && ft.reg = Q && fc.sel = None && ft.sel = None
               && [ r1; r2; r3 ] = Ppmc.cx_rots_sym fc.qubit ft.qubit && [ r4; r5; r6 ] = [ r1; r2; r3 ]
               && Pass_select.is_depth 1 p && f.reg = Q && f.sel = None && (f.kind = Z || f.kind = X)
               && (f.qubit = fc.qubit || f.qubit = ft.qubit) ->
            let axis =
              if f.kind = Z && f.qubit = ft.qubit then [ Ppmc.zq fc.qubit; f ]
              else if f.kind = X && f.qubit = fc.qubit then [ f; Ppmc.xq ft.qubit ]
              else [ f ] in
            { p with raxis = axis } :: go rest
        | _ -> r1 :: go (r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest))
    | r :: rest -> r :: go rest
    | [] -> [] in
  go rs

let merge_run (r : run) : run =
  let rots = if !Pass_select.tof_form = Pass_select.TofAndOpen then conjugate_cx r.rots else r.rots in
  { r with rots = Ppmc.merge_cliffords r.dist rots }

let run (p : rot_ir) : rot_ir = Pass_ir.map_leaves merge_run p
