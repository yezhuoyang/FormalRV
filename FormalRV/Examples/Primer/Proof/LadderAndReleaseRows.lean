import FormalRV.Examples.Primer.Proof.SumRows

/-!
# Primer rows: the rotation, controlled-phase and release rows

This part proves `rzLadder_correct`, a relative phase on a superposition input, `rungCell_correct`, a
controlled phase together with a global one, and `mz_correct`, the corpus's first release and
measuring row, which uses `zeroAt_mzInto_cell` from the release calculus of `MeasAdder.Ancilla`. It
ends by binding the block `gadgetPaper`, which is stated but not proved: its superposition `ensures`
has no writer form (`gadgetPaper_is_on_the_none_arm`).
-/

open FormalRV.QParamSpec.BasisZeroAt

namespace FormalRV.QParamSpec.CorpusPrimer

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §13 `rzLadder` — a relative phase on a superposition input

**The `assumes` is a superposition on purpose, and that is what gives the row content.**
`ExB_HPhase.lean`'s defect list records it as **D6**: on a basis input an `Rz` ladder's phase is
global, the density does not see it, and a verification stated that way is content-free.  (That is
`BasisRail.toVec_outer_phase_blind`, found independently on this rail.)  `|0⟩ + |1⟩` is exactly
the case where the phase survives, and `ExB.rzChainU_relative_phase` is the theorem for it.

The angle convention, checked rather than assumed.  `Circ.Rz q k` lowers to
`BaseUCom.Rz (-(π / 2^k)) q` (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), so `n` copies accumulate `-nπ/2^j`;
and the spec's `ω(-n, 2^(j+1))` is `exp(2πi·(-n)/2^(j+1)) = exp(-iπn/2^j)`.  They agree — but the
sign is the part that had to be looked up, not guessed. -/

qparmspec_def rzLadderReq from "FormalRV/Examples/Primer/primer.prog" for "rzLadder"

theorem rzLadder_binders : rzLadderReq.binders = [] := rfl

theorem rzLadder_body :
    (primerGadgets.find? (fun d => d.name == "rzLadder")).map GadgetDef.body
      = some (Circ.forRange "i" (.lit 0) (.var "n") (Circ.Rz (.var "q0") (.var "j"))) := rfl

theorem rzLadder_assumes : rzLadderReq.assumes
    = some { ket := (Ket.add
        (.w (.ketConst false (.one .q (.var "q0"))))
        (.w (.ketConst true (.one .q (.var "q0"))))) } := rfl

theorem rzLadder_ensures : rzLadderReq.ensures
    = some { ket := (Ket.add
        (.w (.ketConst false (.one .q (.var "q0"))))
        (.smul (.omega (.neg (.var "n")) ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1))))
          (.w (.ketConst true (.one .q (.var "q0")))))) } := rfl

/-- **The corpus's `rzLadder` is `ExB.rzLadder`** — the same term, by `rfl`. -/
theorem rzLadder_body_is_ExB :
    (primerGadgets.find? (fun d => d.name == "rzLadder")).map GadgetDef.body
      = some (FormalRV.QParam.ExB.rzLadder "q0" "n" "i" (.var "j")) := rfl

/-- …and it lowers to the shipped phase chain, at a constant angle: the index expression is
    `j`, which the loop binder `i` does not touch. -/
theorem rzLadder_lower (dim : Nat) (env : VarEnv) (f Q N J : Nat)
    (hq : (GExpr.var "q0").eval env [] = Q) (hn : (GExpr.var "n").eval env [] = N)
    (hj : (GExpr.var "j").eval env [] = J) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt primerGadgets [] (f + 2) env
          (FormalRV.QParam.ExB.rzLadder "q0" "n" "i" (.var "j"))) env 0
      = some (FormalRV.QParam.ExB.rzChainCom dim Q
          (fun _ => -(Real.pi / (2 : ℝ) ^ J)) N) := by
  have hth : (fun k : Nat => -(Real.pi / (2 : ℝ) ^ ((GExpr.var "j").eval (("i", k) :: env) [])))
      = (fun _ : Nat => -(Real.pi / (2 : ℝ) ^ J)) := by
    funext k
    rw [FormalRV.QParam.Ex1.eval_var_cons_ne (by decide : ("i" == "j") = false) k env [], hj]
  rw [FormalRV.QParam.ExB.rzLadder_lowers primerGadgets [] f dim env "q0" "n" "i" (.var "j")
        (by decide) Q N hq hn, hth]

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **`rzLadder` meets its spec**, ∀ `dim`, ∀ `n`, ∀ `q0 < dim`, ∀ rotation index `j`.

`n` `Rz`s on one wire multiply the `|1⟩` branch by `exp(i·Σθ)` and leave `|0⟩` alone — that is
`ExB.rzChainU_relative_phase`, and this row is the join of it to the parse.

The angle convention is the whole arithmetic content.  `Circ.Rz q j` lowers to angle
`-(π/2^j)`, so `n` copies give `-nπ/2^j`; the spec's `ω(-n, 2^(j+1))` is
`exp(2πi·(-n)/2^(j+1)) = exp(-iπn/2^j)`.  Equal — checked against `Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`, not
assumed.

The `assumes` is a superposition, which is what gives the row content: on a basis input this
ladder's phase would be global and the density would not see it (`ExB`'s defect D6, and
`BasisRail.toVec_outer_phase_blind`). -/
theorem rzLadder_correct (F : Nat) (c : Ctx) (dim Q N J : Nat) (hQ : Q < dim) (hd : 0 < dim)
    (hq0 : SExpr.evalF primerDefs F c (SExpr.var "q0") = ((Q : Nat) : ℂ))
    (hnn : SExpr.evalF primerDefs F c (SExpr.var "n") = ((N : Nat) : ℂ))
    (hjj : SExpr.evalF primerDefs F c (SExpr.var "j") = ((J : Nat) : ℂ)) :
    specTriple rzLadderReq primerDefs F c dim
      (FormalRV.QParam.ExB.rzChainCom dim Q (fun _ => -(Real.pi / (2 : ℝ) ^ J)) N) := by
  refine BasisRail.specTriple_of_state_map rzLadderReq primerDefs F c dim hd _ _
    (FormalRV.QParam.ExB.comUnitary_rzChainCom dim Q _ N) _ _
    rzLadder_assumes rzLadder_ensures rfl ?_
  rw [rzLadder_binders]
  have hw : Band.wires primerDefs F c (Band.one Space.q (SExpr.var "q0")) = [Q] := by
    simp [Band.wires, valN_toN hq0]
  have hz : basisOf primerDefs F c (Writer.ketConst false (.one .q (SExpr.var "q0")))
      (fun _ => false) = FormalRV.Framework.update (fun _ => false) Q false := by
    simp only [basisOf, hw]
    rw [FormalRV.QParamSpec.QParamSpec.foldl_setAt_false_eq _ _ (fun _ => rfl)]
    funext k; simp [FormalRV.Framework.update]
  have ho : basisOf primerDefs F c (Writer.ketConst true (.one .q (SExpr.var "q0")))
      (fun _ => false) = FormalRV.Framework.update (fun _ => false) Q true := by
    simp only [basisOf, hw, List.foldl_cons, List.foldl_nil]
    exact BasisRail.setAt_eq_update _ _ _
  show uc_eval _ * Ket.toVec primerDefs F c dim _ = Ket.toVec primerDefs F c dim _
  rw [BasisRail.toVec_add, BasisRail.toVec_add,
      toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl,
      BasisRail.toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, hz, ho,
      FormalRV.QParam.ExB.rzChainU_relative_phase dim Q hQ hd _ (fun _ => false) N]
  congr 1
  -- the two phases: `exp(i · Σ_{k<n} -(π/2^j))` and the parsed `ω(-n, 2^(j+1))`
  have hsum : (∑ _k ∈ Finset.range N, -(Real.pi / (2 : ℝ) ^ J))
      = -((N : ℝ) * (Real.pi / (2 : ℝ) ^ J)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  have h2 : ((2 : ℂ)) ^ ((J : Nat) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have homega : SExpr.evalF primerDefs F c
        (SExpr.omega (SExpr.neg (SExpr.var "n"))
          ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1))))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(N : ℂ)) / ((2 : ℂ) ^ ((J : Nat) + 1))) := by
    rw [show SExpr.evalF primerDefs F c
            (SExpr.omega (SExpr.neg (SExpr.var "n"))
              ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1))))
          = (let kk := SExpr.evalF primerDefs F c (SExpr.neg (SExpr.var "n"))
             let nn := SExpr.evalF primerDefs F c
               ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1)))
             if nn = 0 then 1 else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * kk / nn))
        from by conv_lhs => rw [SExpr.evalF]]
    have hneg : SExpr.evalF primerDefs F c (SExpr.neg (SExpr.var "n")) = -((N : Nat) : ℂ) := by
      rw [show SExpr.evalF primerDefs F c (SExpr.neg (SExpr.var "n"))
            = -(SExpr.evalF primerDefs F c (SExpr.var "n")) from by conv_lhs => rw [SExpr.evalF],
          hnn]
    have hpow : SExpr.evalF primerDefs F c
          ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1)))
        = ((2 : ℂ)) ^ ((J : Nat) + 1) := by
      rw [show SExpr.evalF primerDefs F c ((SExpr.lit 2).pow ((SExpr.var "j").add (SExpr.lit 1)))
            = (SExpr.evalF primerDefs F c (SExpr.lit 2))
              ^ toI (SExpr.evalF primerDefs F c ((SExpr.var "j").add (SExpr.lit 1)))
          from by conv_lhs => rw [SExpr.evalF], evalF_lit_any,
          evalF_add_nat primerDefs F c _ _ J 1 hjj (evalF_lit_any _ _ _ _),
          show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
      rw [zpow_natCast]
      norm_num
    simp only [hneg, hpow, ite_eq_right h2]
  rw [homega]
  congr 1
  have hp : ((2 : ℂ)) ^ ((J : Nat)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_succ]
  push_cast
  field_simp

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **The anti-vacuity witness**, at `q0 = 0`, `n = 1`, `j = 0`, `dim = 1`.

`n = 1` and `j = 0`, not `n = 0`: at `n = 0` the chain is `cskip` and the row holds for the
trivial reason.  At `j = 0` the angle is `-π` — the gate is `Z` — and `ω(-1, 2) = exp(-iπ) = -1`,
so the instance really says `|0⟩ + |1⟩ ↦ |0⟩ − |1⟩`.  That is the phase surviving, which is the
whole point of stating this row on a superposition. -/
theorem rzLadder_row_is_satisfiable (F : Nat) :
    specTriple rzLadderReq primerDefs F
      { vars := [("q0", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ)), ("j", ((0 : Nat) : ℂ))] } 1
      (FormalRV.QParam.ExB.rzChainCom 1 0 (fun _ => -(Real.pi / (2 : ℝ) ^ 0)) 1) := by
  refine rzLadder_correct F _ 1 0 1 0 (by omega) (by omega) ?_ ?_ ?_ <;>
    (refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar])

/-! ## §14 `rungCell` — a controlled phase, and a global one

Both `assumes` and `ensures` name the same basis state, differing by a scalar, so this is §14's
`specTriple_of_phase_eigen` shape exactly — the `embedU` arm, which needs no `0 < dim`.

`Circ.ctrl q (.Rz t k)` has its own lowering arm (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`), ahead of the
general `.ctrl` arm, and the emitted term is definitionally `BaseUCom.controlled_Rz` — so
`QPE.controlled_Rz_acts_on_basis_correct` is the eigenvector fact, already proved. -/

qparmspec_def rungCellReq from "FormalRV/Examples/Primer/primer.prog" for "rungCell"

theorem rungCell_binders :
    rungCellReq.binders = [("u", some (.lit 2)), ("v", some (.lit 2))] := rfl

theorem rungCell_body :
    (primerGadgets.find? (fun d => d.name == "rungCell")).map GadgetDef.body
      = some (Circ.ctrl (((GExpr.var "base").add (.lit 1)).add (.var "k"))
                (Circ.Rz (.var "base") ((GExpr.var "k").add (.lit 1)))) := rfl

theorem rungCell_assumes : rungCellReq.assumes
    = some { ket := .w (.tensor
        (.ketE (.var "u") (.one .q (((SExpr.var "base").add (.lit 1)).add (.var "k"))))
        (.ketE (.var "v") (.one .q (.var "base")))) } := rfl

theorem rungCell_ensures : rungCellReq.ensures
    = some { ket := (Ket.smul
        (.omega (.neg ((SExpr.var "u").mul (SExpr.var "v")))
          ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2))))
        (.w (.tensor
          (.ketE (.var "u") (.one .q (((SExpr.var "base").add (.lit 1)).add (.var "k"))))
          (.ketE (.var "v") (.one .q (.var "base")))))) } := rfl

/-- **…and it lowers to `controlled_Rz`** — the dedicated arm's emitted term is that
    constant, so this is `rfl` once the `0 +` offsets are normalised. -/
theorem rungCell_lower (dim : Nat) (env : VarEnv) (B K : Nat)
    (hb : (GExpr.var "base").eval env [] = B) (hk : (GExpr.var "k").eval env [] = K) :
    (Circ.ctrl (((GExpr.var "base").add (.lit 1)).add (.var "k"))
        (Circ.Rz (.var "base") ((GExpr.var "k").add (.lit 1)))).toBaseCom [] dim env 0
      = some (Com.embedU (FormalRV.SQIRPort.controlled_Rz (B + 1 + K) B
          (-(Real.pi / (2 : ℝ) ^ (K + 1))))) := by
  have he1 : ((((GExpr.var "base").add (.lit 1)).add (.var "k")).eval env []) = B + 1 + K := by
    show (GExpr.var "base").eval env [] + (GExpr.lit 1).eval env []
        + (GExpr.var "k").eval env [] = _
    rw [hb, hk]; rfl
  have he2 : (((GExpr.var "k").add (.lit 1)).eval env []) = K + 1 := by
    show (GExpr.var "k").eval env [] + (GExpr.lit 1).eval env [] = _
    rw [hk]; rfl
  conv_lhs => rw [Circ.toBaseCom]
  rw [he1, he2, hb]
  simp only [Nat.zero_add]
  rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **`rungCell` meets its spec**, ∀ `dim`, ∀ `base`, ∀ `k`, ∀ `u v < 2`.

A controlled `Rz` is diagonal: it multiplies the basis state by `exp(iλ)` exactly when both wires
carry `1`, and by `1` otherwise.  That is `SQIRPort.controlled_Rz_acts_on_basis_correct`, and the
row is the join of it to the parse.

The angle again, checked: `Circ.Rz t (k+1)` contributes `λ = -(π/2^(k+1))`, and the spec's
`ω(-(u·v), 2^(k+2))` is `exp(-2πi·uv/2^(k+2)) = exp(-iπ·uv/2^(k+1))`.  At `u = v = 1` that is
`exp(iλ)`; otherwise `uv = 0` and both sides are `1`.

This is a global phase, so `specTriple` cannot see it
(`BasisRail.toVec_outer_phase_blind`) — which is why the driver takes the eigenvector equation
and this row really does pin the parsed scalar. -/
theorem rungCell_correct (F : Nat) (c : Ctx) (dim B K : Nat) (hlt : B + 1 + K < dim)
    (hb : ∀ (z w : ℂ), SExpr.evalF primerDefs F ((c.withVar "u" z).withVar "v" w)
            (SExpr.var "base") = ((B : Nat) : ℂ))
    (hk : ∀ (z w : ℂ), SExpr.evalF primerDefs F ((c.withVar "u" z).withVar "v" w)
            (SExpr.var "k") = ((K : Nat) : ℂ)) :
    specTriple rungCellReq primerDefs F c dim
      (Com.embedU (FormalRV.SQIRPort.controlled_Rz (B + 1 + K) B
        (-(Real.pi / (2 : ℝ) ^ (K + 1))))) := by
  refine BasisRail.specTriple_of_phase_eigen rungCellReq primerDefs F c dim _ _ _
    rungCell_assumes rungCell_ensures ?_
  rw [rungCell_binders]
  intro ju hju
  rw [show toN (SExpr.evalF primerDefs F c (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hju
  intro jv hjv
  rw [show toN (SExpr.evalF primerDefs F (c.withVar "u" ((ju : Nat) : ℂ)) (SExpr.lit 2)) = 2 from by
        simp [SExpr.evalF, toN, toI]] at hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hne : B + 1 + K ≠ B := by omega
  have hqn : toN (SExpr.evalF primerDefs F cc
      ((((SExpr.var "base").add (.lit 1)).add (.var "k")))) = B + 1 + K :=
    valN_toN (evalF_add_nat primerDefs F cc _ _ (B + 1) K
      (evalF_add_nat primerDefs F cc _ _ B 1 (hb _ _) (evalF_lit_any _ _ _ _)) (hk _ _))
  have hbn : toN (SExpr.evalF primerDefs F cc (SExpr.var "base")) = B := valN_toN (hb _ _)
  have hcq : Band.wires primerDefs F cc
      (Band.one Space.q (((SExpr.var "base").add (.lit 1)).add (.var "k"))) = [B + 1 + K] := by
    simp [Band.wires, hqn]
  have hct : Band.wires primerDefs F cc (Band.one Space.q (SExpr.var "base")) = [B] := by
    simp [Band.wires, hbn]
  have hu : toN (SExpr.evalF primerDefs F cc (SExpr.var "u")) = ju := by
    refine valN_toN ?_; refine valN_var _ _ _ _ _ ?_
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hv : toN (SExpr.evalF primerDefs F cc (SExpr.var "v")) = jv := by
    refine valN_toN ?_; refine valN_var _ _ _ _ _ ?_
    rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  set g : BasisFn := basisOf primerDefs F cc
      (Writer.tensor
        (.ketE (.var "u") (.one .q (((SExpr.var "base").add (.lit 1)).add (.var "k"))))
        (.ketE (.var "v") (.one .q (SExpr.var "base")))) (fun _ => false) with hg
  have hgq : g (B + 1 + K) = Nat.testBit ju 0 := by
    simp [hg, basisOf, writeBits, hcq, hct, hu, hv, List.zipIdx, setAt, hne]
  have hgt : g B = Nat.testBit jv 0 := by
    simp [hg, basisOf, writeBits, hcq, hct, hu, hv, List.zipIdx, setAt]
  show uc_eval _ * Ket.toVec primerDefs F cc dim _ = _ • Ket.toVec primerDefs F cc dim _
  rw [toVec_of_isBasis _ _ _ _ _ rfl, ← hg,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim (B + 1 + K) B
        (by omega) (by omega) (by omega) _ g, hgq, hgt]
  congr 1
  -- the parsed `ω` is that eigenvalue
  have h2 : ((2 : ℂ)) ^ ((K : Nat) + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have homega : SExpr.evalF primerDefs F cc
        (SExpr.omega (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
          ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2))))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-((ju * jv : Nat) : ℂ))
          / ((2 : ℂ) ^ ((K : Nat) + 2))) := by
    rw [show SExpr.evalF primerDefs F cc
            (SExpr.omega (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
              ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2))))
          = (let kk := SExpr.evalF primerDefs F cc (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
             let nn := SExpr.evalF primerDefs F cc
               ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2)))
             if nn = 0 then 1 else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * kk / nn))
        from by conv_lhs => rw [SExpr.evalF]]
    have hneg : SExpr.evalF primerDefs F cc
          (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v"))) = -((ju * jv : Nat) : ℂ) := by
      rw [show SExpr.evalF primerDefs F cc (SExpr.neg ((SExpr.var "u").mul (SExpr.var "v")))
            = -(SExpr.evalF primerDefs F cc ((SExpr.var "u").mul (SExpr.var "v")))
          from by conv_lhs => rw [SExpr.evalF],
          evalF_mul_nat primerDefs F cc _ _ ju jv
            (valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]))
            (valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]))]
    have hpow : SExpr.evalF primerDefs F cc
          ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2)))
        = ((2 : ℂ)) ^ ((K : Nat) + 2) := by
      rw [show SExpr.evalF primerDefs F cc ((SExpr.lit 2).pow ((SExpr.var "k").add (SExpr.lit 2)))
            = (SExpr.evalF primerDefs F cc (SExpr.lit 2))
              ^ toI (SExpr.evalF primerDefs F cc ((SExpr.var "k").add (SExpr.lit 2)))
          from by conv_lhs => rw [SExpr.evalF], evalF_lit_any,
          evalF_add_nat primerDefs F cc _ _ K 2 (hk _ _) (evalF_lit_any _ _ _ _),
          show ∀ m : Nat, toI ((m : ℂ)) = (m : ℤ) from by intro m; simp [toI]]
      rw [zpow_natCast]
      norm_num
    simp only [hneg, hpow, ite_eq_right h2]
  rw [homega]
  have hp : ((2 : ℂ)) ^ ((K : Nat) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  interval_cases ju <;> interval_cases jv <;>
    simp only [Nat.testBit_zero, Nat.zero_mul, Nat.mul_zero, Nat.mul_one, Nat.one_mul] <;>
    norm_num <;>
    · congr 1
      rw [show ((2 : ℂ)) ^ ((K : Nat) + 2) = (2 : ℂ) ^ (K : Nat) * 4 from by ring,
          show ((2 : ℂ)) ^ ((K : Nat) + 1) = (2 : ℂ) ^ (K : Nat) * 2 from by ring]
      have hk0 : ((2 : ℂ)) ^ ((K : Nat)) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
      ring

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic in
/-- **The anti-vacuity witness**, at `base = 0`, `k = 0`, `dim = 2`.

At `k = 0` the angle is `-π/2` — the gate is a controlled-`S` — and `ω(-1, 4) = exp(-iπ/2) = -i`,
so the `u = v = 1` branch really multiplies by `-i`.  A witness at a `k` where the phase collapsed
to `1` would exercise nothing. -/
theorem rungCell_row_is_satisfiable (F : Nat) :
    specTriple rungCellReq primerDefs F
      { vars := [("base", ((0 : Nat) : ℂ)), ("k", ((0 : Nat) : ℂ))] } 2
      (Com.embedU (FormalRV.SQIRPort.controlled_Rz (0 + 1 + 0) 0
        (-(Real.pi / (2 : ℝ) ^ (0 + 1))))) := by
  refine rungCell_correct F _ 2 0 0 (by omega) ?_ ?_ <;>
    (intro z w; refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])

/-! ## §15 `mz` — the corpus's first release row, and its first measuring one

Every row above this one is a unitary conjugation.  `mz` measures, and the point of the gadget is
that the measured wire comes back to `|0⟩` *whatever amplitudes it carried* — which is why the
`ensures` is proved below without ever evaluating `cos(theta)`, `sin(theta)` or
`ω(phaseNum, phaseDen)`.  The release calculus already had this; the row is the weld.

**`gadget mz`'s body *is* `Circ.mzInto`.**  `measure q0 ↦ c[cb]` + `when c[cb]: X(q0)` parses to
`Circ.measure (.var "q0") (.var "cb") ⨾ Circ.cif (.var "cb") (.X (.var "q0"))` (`#eval`'d, not
guessed), which is `Circ.mzInto` unfolded, and `zeroAt_mzInto_cell` is stated at exactly that pair
of `Com.meas`es.  So the whole mathematical content is borrowed and the row is the
`satisfiesWriter` bookkeeping around it.

**The record base `cb` is a gadget parameter.**  Classical bits are 0-based per unit, consecutive,
and never reused, so the header is `[q: q0 + 1, c: cb + 1](q0, cb)`, as in `gadgetPaper` and the
other corpus gadgets that take a base: a bare `c[0]` would target slot `0` at every instantiation.
The proof body never evaluates an amplitude.

**This row proves the `ensures` and not the `outcomes`, because of a reader defect.**  `parseSlot`
builds `c[cb]` as `#rec + cb`; `parseFile` substitutes the declared `q:` width for a program but
`dropRecBase` deletes it for a gadget (`Parser.lean`), so the body's slot is the bare wire `cb` —
which is what the `#eval` above shows.  The spec half has no counterpart: `ctxOf` sets
`rbase :=` the declared width for every block, and `mzReq.qWidth` is `some (q0 + 1)`.  So
`Pr[ c[cb] = … ]` reads wire `q0 + 1 + cb`, which this circuit never touches.  `c[cb]` is what
`GRAMMAR.md` §9.6 prescribes for a gadget, so the defect is in the reader, not the spec.

`requires` carries `cb + 1 ≤ dim ∧ q0 + 1 ≤ cb`, which separates the record slot from the measured
wire for every instantiation (at `q0 = cb` the lowering would be a measure-and-reset whose `cif`
never fires).  The `ensures` names `Space.q` only, so no `recBase` hypothesis appears below, and the
row's two arithmetic hypotheses `Q + 1 ≤ CB` and `CB + 1 ≤ dim` are the two conjuncts of
`requires`; they give `Q ≠ CB` and `Q < dim`. -/

qparmspec_def mzReq from "FormalRV/Examples/Primer/primer.prog" for "mz"

theorem mz_binders : mzReq.binders = [] := rfl

/-- The `ensures` is a bare writer, so `specTriple` takes its `satisfiesWriter` branch. -/
theorem mz_ensures : mzReq.ensures
    = some { ket := .w (.ketConst false (.one .q (.var "q0"))) } := rfl

/-- **And the `assumes` is not** — a two-term superposition with a root-of-unity phase on the
    `|1⟩` leg.  Pinned because the proof below deliberately never evaluates any of it. -/
theorem mz_assumes : mzReq.assumes
    = some { ket := (Ket.smul (SExpr.cos (SExpr.var "theta"))
                        (.w (.ketConst false (.one .q (.var "q0"))))).add
                    (Ket.smul (SExpr.mul (SExpr.omega (.var "phaseNum") (.var "phaseDen"))
                                (SExpr.sin (.var "theta")))
                        (.w (.ketConst true (.one .q (.var "q0"))))) } := rfl

/-- **`mz` lowers to the two `Com.meas`es `zeroAt_mzInto_cell` is about.**
    Note the asymmetry, which is `toBaseCom`'s and not a typo: the qubit index carries `off`, the
    record index does not (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`).  It is the arm-for-arm image of `Circ.runAt`
    and is pinned by `EmbedIsAMap`'s `RecordFree`; it holds for programs and gadgets alike.
    The record index is the caller-supplied `CB`, so the asymmetry is visible in the statement. -/
theorem mz_lower (dim Q CB off : Nat) :
    (FormalRV.QParam.elabAt primerGadgets [] 8 [("q0",Q),("cb",CB)]
        (Circ.call "mz" [GExpr.var "q0", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("q0",Q),("cb",CB)] off
      = some (Com.useq (Com.meas (off+Q) (Com.embedU (BaseUCom.X CB)) Com.cskip)
                       (Com.meas CB (Com.embedU (BaseUCom.X (off+Q))) Com.cskip)) := rfl

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix in
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt) in
open FormalRV.Examples.MeasAdder.Ancilla (zeroAt_mzInto_cell) in
/-- **`mz` meets its `ensures` — the measured wire is released to `|0⟩`**, ∀ `dim`, ∀ `q0`,
and at every amplitude the `assumes` can carry.

The three steps, all borrowed: the input is `|0⟩` at the record wire (wire `CB` lies outside the
band `q[q0] = [Q]` because `Q + 1 ≤ CB`, and `Ket.toVec`'s ambient assignment is `fun _ => false`),
`zeroAt_mzInto_cell` runs the release, and `satisfiesWriter_ketConst_of_support` turns the one-sided
support into the writer.  `outer_conjTranspose` discharges the Hermiticity side condition.

**The `theta`/`phaseNum`/`phaseDen` parameters are never evaluated, on purpose.**  `hv` pushes the
projector through `toVec_add` and both `toVec_smul`s and lands on the two basis legs; the scalars
ride along untouched.  A proof that needed their values would be claiming something the gadget does
not do — and would not survive the `assumes` being reparameterised.

**The two arithmetic hypotheses are the block's own `requires`, conjunct for conjunct**:
`hCBd` is `cb + 1 ≤ dim` and `hQCB` is `q0 + 1 ≤ cb`.  The remaining two conjuncts are not needed
and are not assumed — `q0 < dim` follows from these two, and `0 < phaseDen` guards an amplitude
this proof never looks at.  There is deliberately no hypothesis about `cb`'s *value* in `c`:
`assumes` and `ensures` name `Space.q` only, so `CB` enters through the `Com` and nowhere else. -/
theorem mz_correct (de : DefEnv) (fuel : Nat) (c : Ctx) (dim Q CB : Nat)
    (hQ : toN (SExpr.evalF de fuel c (SExpr.var "q0")) = Q)
    (hCBd : CB + 1 ≤ dim) (hQCB : Q + 1 ≤ CB) :
    specTriple mzReq de fuel c dim
      (Com.useq (Com.meas Q (Com.embedU (BaseUCom.X CB)) Com.cskip)
                (Com.meas CB (Com.embedU (BaseUCom.X Q)) Com.cskip)) := by
  set KA : Ket :=
    (Ket.smul (SExpr.cos (SExpr.var "theta"))
        (.w (.ketConst false (.one .q (.var "q0"))))).add
    (Ket.smul (SExpr.mul (SExpr.omega (.var "phaseNum") (.var "phaseDen"))
                (SExpr.sin (.var "theta")))
        (.w (.ketConst true (.one .q (.var "q0"))))) with hKA
  -- The one place the `requires` conjunct `Q + 1 ≤ CB` (`hQCB`) is spent.
  have hQne : Q ≠ CB := by omega
  have hw : Band.wires de fuel c (Band.one Space.q (SExpr.var "q0")) = [Q] := by
    simp [Band.wires, hQ]
  -- Both basis legs read `false` at the record wire `CB`: `ketConst` writes only its own band, and
  -- that band is `[Q]` with `Q ≠ CB`.
  have hb : ∀ bit : Bool,
      basisOf de fuel c (Writer.ketConst bit (Band.one Space.q (SExpr.var "q0")))
        (fun _ => false) CB = false := by
    intro bit
    simp [basisOf, hw, setAt, Ne.symm hQne]
  have hv : BaseUCom.proj CB dim false * Ket.toVec de fuel c dim KA
      = Ket.toVec de fuel c dim KA := by
    rw [hKA, toVec_add, toVec_smul, toVec_smul,
      toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      proj_false_on_f_to_vec dim CB (by omega) _,
      proj_false_on_f_to_vec dim CB (by omega) _,
      hb false, hb true]
    simp
  have hz : ZeroAt dim CB (Ket.toVec de fuel c dim KA * (Ket.toVec de fuel c dim KA)ᴴ) := by
    show BaseUCom.proj CB dim false * _ = _
    rw [← Matrix.mul_assoc, hv]
  unfold specTriple
  rw [mz_binders]
  -- the residual `underBinders … []` is definitionally the body but `rw` cannot see through it.
  show satisfiesWriter de fuel c dim
      (Writer.ketConst false (Band.one Space.q (SExpr.var "q0")))
      (c_eval _ (Ket.toVec de fuel c dim KA * (Ket.toVec de fuel c dim KA)ᴴ))
  refine satisfiesWriter_ketConst_of_support de fuel c dim _ _ _ _
    (outer_conjTranspose _) ?_
  rw [hw]
  intro q hq
  have hqQ : q = Q := by simpa using! hq
  subst hqQ
  exact zeroAt_mzInto_cell dim q CB hQne _ hz

/-- **The anti-vacuity witness**, at `q0 = 1`, `cb = 2`, `dim = 4` — and the lowering is supplied
    by `mz_lower` rather than assumed, so the row is a theorem about the circuit the file really
    parses to, not about a hand-built `Com`.

    **Not sampled at a degenerate point.**  `q0 = 1` rather than `0`, so the measured wire is not
    the ambient `0`; `cb = 2 ≠ q0`, so the record slot is a genuinely different wire and the `cif`
    can fire; and `dim = 4 > cb + 1`, so the projector is not at the last wire.  The second of
    these is a conjunct of `requires`, and `mz_correct` demands it. -/
theorem mz_row_is_satisfiable (de : DefEnv) (fuel : Nat) :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt primerGadgets [] 8 [("q0",1),("cb",2)]
          (Circ.call "mz" [GExpr.var "q0", GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 4 [("q0",1),("cb",2)] 0 = some C
      ∧ specTriple mzReq de fuel
          { vars := [("q0", ((1 : Nat) : ℂ)), ("cb", ((2 : Nat) : ℂ))] } 4 C := by
  refine ⟨_, mz_lower 4 1 2 0, mz_correct de fuel _ 4 1 2 ?_ (by omega) (by omega)⟩
  rw [valN_var _ _ _ _ (1 : Nat) (by simp [Ctx.lookupVar])]
  simp [toN, toI]


/-! ## §Z  `gadgetPaper` — the last corpus block that could not be *stated*.

`specTriple <Req> …` needs a `Req`, and this block had no `qparmspec_def`.  It does now, so the
row is statable.  It is not yet provable: `gp_none_arm` records that its `ensures` is a genuine
superposition (`Σ x < 2^n . α(x) · (…)`), so `Assertion.asWriter` is `none` and `specTriple`
dispatches to the full-`dim` density equality — which is false for this block, because it measures
and leaves its record wire in a `[0.5, 0.5]` mixture while the data marginal is exact.
A `Writer` cannot express a superposition, so the sound `some w` arm is unreachable for this
block by construction and no `.prog` rewrite can move it there — unlike `groverProgram`/`shor`,
whose `ensures` could be (and were) repaired as writers.  The `none` arm itself has to be
corrected; that is what `QParamMeaning.lean`'s own §1c docstring prescribes and what its dangling
pointer to the never-written `specTripleStabilises` was for. -/

qparmspec_def gadgetPaperReq from "FormalRV/Examples/Primer/primer.prog" for "gadgetPaper"

/-- the `∀α` binder, and nothing else. -/
theorem gadgetPaper_binders : gadgetPaperReq.binders.map Prod.fst = ["α"] := rfl

/-- The arm.  `false` = the known-wrong full-`dim` density equality. -/
theorem gadgetPaper_is_on_the_none_arm :
    (gadgetPaperReq.ensures.bind Assertion.asWriter).isSome = false := rfl

/-- **The block claims to restore its input exactly** — `assumes` is `ensures`, by `rfl`.
    That is what makes it a measurement-based kickback cancellation and not a state map. -/
theorem gadgetPaper_assumes_eq_ensures : gadgetPaperReq.assumes = gadgetPaperReq.ensures := rfl

theorem gadgetPaper_present :
    (gadgetPaperReq.assumes.isSome && gadgetPaperReq.ensures.isSome) = true := rfl

#print axioms gadgetPaper_binders
#print axioms gadgetPaper_is_on_the_none_arm
#print axioms gadgetPaper_assumes_eq_ensures

end FormalRV.QParamSpec.CorpusPrimer
