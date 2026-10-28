import FormalRV.Examples.MeasAdder.Proof.MeasInteriorRevRow

/-!
# MeasAdder rows: the gidneyMeasFirstRev and measANDNRelease rows

This part proves the last two measuring rows. `ReadsAt` combines `ZeroAt` and `OneAt` with its
transport rules (`readsAt_embedU_comm` through `readsAt_pureOf`), and `gidneyMeasFirstRev_correct`
proves the first release cell's row from `vMFirstNat` and the transported correction body
(`gmfrFix_release`). `measANDNRelease_correct` then proves the release cell as an explicit two-term
mixture: `marCell_channel` gives the channel, `specTriple_of_basis_mixture` is the driver whose output
may be mixed, and `measANDNRelease_output_is_not_pure` shows the mixture is real.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt



namespace FormalRV.Examples.MeasAdder



open FormalRV.QParamSpec.QParamSpec

open FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.Program.GateLang

open FormalRV.Framework

open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt)
open FormalRV.Examples.MeasAdder.Ancilla (OneAt projAt_conj_comm projAt_conj_proj
  zeroAt_release_cell zeroAt_X_of_oneAt)
open FormalRV.Examples.MeasAdder.Spec (maFix maFix_toBaseCom maFix_fixes_smul_pureOf
  mxInto_chan_mixture)

/-! ## §15 `gidneyMeasFirstRev` — the first release cell, and the only one at
literal wires

```
gadget gidneyMeasFirstRev[q: 5, c: cb+1](cb):
  CX(2, 4)
  CX(2, 3)
  H(2)
  measure 2 ↦ c[cb]
  when c[cb]: X(1); CZ(0, 1); X(1); X(2)
ensures {{ |vMFirst(x)⟩_q[0, 5) }}
```

The reverse-sweep counterpart of §6's `gidneyFirst`: five literal wires, no `i`, so the band can
be ENUMERATED and the row reads back cell by cell exactly as §6 does.  What it does NOT share
with §6 is the channel — the `H(2)`/measure/feed-forward makes the output a mixture, so the row
runs on §12b's support driver and on the release calculus below, not on
`specTriple_of_basis_relabel`.

`5 ≤ cb` is the block's `requires` and it is LOAD-BEARING: `zeroAt_release_cell` needs the record
slot to start at `|0⟩`, and the `assumes` band writes `x`'s bits over wires `0..4`.  §15g CONTROL 2
exhibits the dirty slot at `cb = 2`.

**THE ROW STEM MUST BE THE BLOCK NAME.**  This row was developed as `gmfr_*`;
`scripts/surveys/survey_basis_rows.py` matches a `.prog` block to its `<blockName>_correct` theorem through
an explicit ALIAS table and NOTHING ELSE, so an abbreviated stem does not inflate the ledger — it
silently DEFLATES it, and the row reads as unproved.  Spelled out, it counts. -/

/-! ### §15a `ReadsAt` — `ZeroAt`/`OneAt` at once, and its transport rules -/

def ReadsAt (dim q : Nat) (v : Bool) (ρ : DensityMat dim) : Prop := proj q dim v * ρ = ρ

theorem readsAt_embedU_comm (dim q : Nat) (v : Bool) (u : BaseUCom dim)
    (hc : proj q dim v * uc_eval u = uc_eval u * proj q dim v)
    (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval (Com.embedU u) ρ) :=
  projAt_conj_comm dim q v (uc_eval u) hc ρ h

theorem readsAt_embedU_fresh (dim q : Nat) (v : Bool) (u : BaseUCom dim)
    (hfr : BaseUCom.is_fresh q u) (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval (Com.embedU u) ρ) :=
  readsAt_embedU_comm dim q v u
    (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr (BaseUCom.bool_to_matrix v)) ρ h

theorem readsAt_X_flip (dim q : Nat) (v : Bool) (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q (!v) (c_eval (Com.embedU (BaseUCom.X q)) ρ) := by
  show proj q dim (!v) * (uc_eval (BaseUCom.X q : BaseUCom dim) * ρ
      * (uc_eval (BaseUCom.X q : BaseUCom dim))ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_X_swap dim q (!v), Bool.not_not,
    Matrix.mul_assoc (uc_eval (BaseUCom.X q : BaseUCom dim)) (proj q dim v) ρ, h]
  rfl

theorem readsAt_meas (dim q m : Nat) (v : Bool) (hqm : q ≠ m) (A B : BaseCom dim)
    (hA : ∀ σ : DensityMat dim, ReadsAt dim q v σ → ReadsAt dim q v (c_eval A σ))
    (hB : ∀ σ : DensityMat dim, ReadsAt dim q v σ → ReadsAt dim q v (c_eval B σ))
    (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval (Com.meas m A B) ρ) := by
  show proj q dim v * (c_eval A (proj m dim true * ρ * (proj m dim true)ᴴ)
      + c_eval B (proj m dim false * ρ * (proj m dim false)ᴴ)) = _
  rw [Matrix.mul_add, hA _ (projAt_conj_proj dim q m v true hqm ρ h),
    hB _ (projAt_conj_proj dim q m v false hqm ρ h)]
  rfl

theorem readsAt_cskip (dim q : Nat) (v : Bool) (ρ : DensityMat dim) (h : ReadsAt dim q v ρ) :
    ReadsAt dim q v (c_eval Com.cskip ρ) := h

theorem readsAt_pureOf (dim q : Nat) (f : BasisFn) (hq : q < dim) :
    ReadsAt dim q (f q) (pureOf dim f) := by
  show proj q dim (f q) * (f_to_vec dim f * (f_to_vec dim f)ᴴ) = _
  rw [← Matrix.mul_assoc]
  show (proj q dim (f q) * f_to_vec dim f) * (f_to_vec dim f)ᴴ = _
  rw [f_to_vec_proj_eq dim q hq (f q) f rfl]
  rfl

/-- **A `controlled_Rz` IS DIAGONAL, SO IT COMMUTES WITH EVERY COMPUTATIONAL-BASIS READING
— INCLUDING AT ITS OWN CONTROL AND TARGET.**

This is the one operator fact the row needed and the tree did not have in this form.  The corpus's
`CZ(0,1)` lowers (`GateLangLower.lean:133`, the `.ctrl q (.Rz t k)` arm) to exactly
`SQIRPort.controlled_Rz 0 1 (-(π/2^0))`, and `BaseUCom.is_fresh` is FALSE at wires `0` and `1` — so
`pad_u_comm_uc_eval_of_fresh` cannot carry a reading of wire `0` or `1` past the correction.
`controlled_Rz_acts_on_basis_correct` says the gate SCALES every `f_to_vec`, and a scalar commutes
with a projector, so the commutation holds at every wire whatsoever. -/
theorem proj_comm_crz (dim w q t : Nat) (hw : w < dim) (hq : q < dim) (ht : t < dim)
    (hqt : q ≠ t) (v : Bool) (lam : ℝ) :
    proj w dim v * uc_eval (FormalRV.SQIRPort.controlled_Rz q t lam : BaseUCom dim)
      = uc_eval (FormalRV.SQIRPort.controlled_Rz q t lam : BaseUCom dim) * proj w dim v := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc,
    FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam f,
    Matrix.mul_smul, f_to_vec_proj dim w hw v f, Matrix.mul_assoc,
    f_to_vec_proj dim w hw v f, Matrix.mul_smul,
    FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt lam f,
    smul_comm]

/-! ### §15b the `define` this row reads — `relV` is §12a's; `vMFirst` is here -/

theorem vMFirst_lookup : maDefs.find? (fun p => p.1 == "vMFirst")
    = some ("vMFirst", { params := ["x"],
                         body := SExpr.app "relV" [.lit 2,
                                   SExpr.app "cxV" [.lit 2, .lit 3,
                                     SExpr.app "cxV" [.lit 2, .lit 4, .var "x"]]] }) := rfl

theorem ma_vMFirst_unfold (F : Nat) (c : Ctx) (X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vMFirst" [X])
      = SExpr.evalF maDefs F
          { c with vars := [("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          (SExpr.app "relV" [.lit 2,
            SExpr.app "cxV" [.lit 2, .lit 3,
              SExpr.app "cxV" [.lit 2, .lit 4, .var "x"]]]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [vMFirst_lookup]
  rfl

/-- the arithmetic model of `gidneyMeasFirstRev`'s body — pinned to the parse by
    `ma_vMFirst_value`, so it is the FILE's `define`, read, and not a second model. -/
def vMFirstNat (x : Nat) : Nat := relNat 2 (cxNat 2 3 (cxNat 2 4 x))

theorem ma_vMFirst_value (F : Nat) (c : Ctx) (X : SExpr) (x : Nat)
    (hx : SExpr.evalF maDefs (F+6) c X = (x : ℂ)) :
    SExpr.evalF maDefs (F+7) c (SExpr.app "vMFirst" [X]) = ((vMFirstNat x : Nat) : ℂ) := by
  rw [ma_vMFirst_unfold (F+6) c X, hx]
  set c' : Ctx := { c with vars := [("x", (x:ℂ))] ++ c.vars } with hc'
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have h1 := ma_cxV_value F c' (.lit 2) (.lit 4) (.var "x") 2 4 x
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (hvx (F+3))
  have h2 := ma_cxV_value (F+1) c' (.lit 2) (.lit 3) _ 2 3 (cxNat 2 4 x)
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) h1
  exact ma_relV_value (F+4) c' (.lit 2) _ 2 (cxNat 2 3 (cxNat 2 4 x))
    (evalF_lit_any _ _ _ _) h2

/-! ### the five bits of `vMFirstNat` — the arithmetic side of the row.
    Circuit side is `CX(2,4); CX(2,3); H(2); measure 2; when: … X(2)`, i.e.
      wire4 ↦ b4 ⊕ b2,  wire3 ↦ b3 ⊕ b2,  wire2 ↦ 0,  wires 0/1 untouched. -/

macro "vmf_bits " v:ident : tactic =>
  `(tactic|
    (simp only [vMFirstNat, testBit_relNat, testBit_cxNat]
     generalize Nat.testBit $v 0 = b0
     generalize Nat.testBit $v 1 = b1
     generalize Nat.testBit $v 2 = b2
     generalize Nat.testBit $v 3 = b3
     generalize Nat.testBit $v 4 = b4
     revert b0 b1 b2 b3 b4
     decide))

theorem vMFirst_bit0 (x : Nat) : Nat.testBit (vMFirstNat x) 0 = Nat.testBit x 0 := by vmf_bits x
theorem vMFirst_bit1 (x : Nat) : Nat.testBit (vMFirstNat x) 1 = Nat.testBit x 1 := by vmf_bits x
theorem vMFirst_bit2 (x : Nat) : Nat.testBit (vMFirstNat x) 2 = false := by vmf_bits x
theorem vMFirst_bit3 (x : Nat) :
    Nat.testBit (vMFirstNat x) 3 = (Nat.testBit x 3 ^^ Nat.testBit x 2) := by vmf_bits x
theorem vMFirst_bit4 (x : Nat) :
    Nat.testBit (vMFirstNat x) 4 = (Nat.testBit x 4 ^^ Nat.testBit x 2) := by vmf_bits x

/-! ### §15c the pins of the block, and the lowering -/

theorem gidneyMeasFirstRev_binders : maGidneyMeasFirstRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.lit 5)))] := rfl

theorem gidneyMeasFirstRev_assumes : maGidneyMeasFirstRevReq.assumes
    = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 5))) } := rfl

theorem gidneyMeasFirstRev_ensures : maGidneyMeasFirstRevReq.ensures
    = some { ket := .w (.ketE (.app "vMFirst" [.var "x"]) (.range .q (.lit 0) (.lit 5))) } := rfl

/-- the `when c[cb]:` body, EXACTLY as the lowering emits it. -/
noncomputable abbrev gmfrFix (dim : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X 1))
    (Com.useq (Com.embedU (FormalRV.SQIRPort.controlled_Rz 0 1 (-(Real.pi / (2:ℝ)^(0:Nat)))))
      (Com.useq (Com.embedU (BaseUCom.X 1)) (Com.embedU (BaseUCom.X 2))))

/-- the whole gadget at `off = 0`, record slot `CB`. -/
noncomputable abbrev gmfrCom (dim CB : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
    (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
      (Com.useq (Com.embedU (BaseUCom.H 2))
        (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
          (Com.meas CB (gmfrFix dim) Com.cskip))))

/-- **`gidneyMeasFirstRev` LOWERS TO `gmfrCom`.**  Note the asymmetry, which is
    `toBaseCom`'s: the QUBIT index carries `off`, the RECORD index does not
    (`GateLangLower.lean:108`), so the slot is the bare `CB`. -/
theorem gidneyMeasFirstRev_lower (dim off CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", CB)]
        (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("cb", CB)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+4)))
               (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
                 (Com.useq (Com.embedU (BaseUCom.H (off+2)))
                   (Com.useq (Com.meas (off+2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
                     (Com.meas CB
                       (Com.useq (Com.embedU (BaseUCom.X (off+1)))
                         (Com.useq (Com.embedU
                             (FormalRV.SQIRPort.controlled_Rz (off+0) (off+1)
                               (-(Real.pi / (2:ℝ)^(0:Nat)))))
                           (Com.useq (Com.embedU (BaseUCom.X (off+1)))
                                     (Com.embedU (BaseUCom.X (off+2))))))
                       Com.cskip))))) := rfl

theorem gidneyMeasFirstRev_lower_zero (dim CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", CB)]
        (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("cb", CB)] 0
      = some (gmfrCom dim CB) := rfl

/-! ### §15d the correction body, transported -/

/-- the correction preserves a reading at any wire OTHER than `1` and `2`. -/
theorem gmfrFix_reads_off (dim w : Nat) (v : Bool) (hw : w < dim) (h0 : (0:Nat) < dim)
    (h1 : (1:Nat) < dim) (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    (σ : DensityMat dim) (h : ReadsAt dim w v σ) : ReadsAt dim w v (c_eval (gmfrFix dim) σ) :=
  readsAt_embedU_fresh dim w v (BaseUCom.X 2) hw2 _
    (readsAt_embedU_fresh dim w v (BaseUCom.X 1) hw1 _
      (readsAt_embedU_comm dim w v _
          (proj_comm_crz dim w 0 1 hw h0 h1 (by omega) v _) _
        (readsAt_embedU_fresh dim w v (BaseUCom.X 1) hw1 σ h)))

/-- …and at wire `1` the two `X`s cancel, so it preserves the reading there too. -/
theorem gmfrFix_reads_one (dim : Nat) (v : Bool) (h0 : (0:Nat) < dim) (h1 : (1:Nat) < dim)
    (σ : DensityMat dim) (h : ReadsAt dim 1 v σ) : ReadsAt dim 1 v (c_eval (gmfrFix dim) σ) := by
  have n12 : (1:Nat) ≠ 2 := by omega
  have step : ReadsAt dim 1 (!(!v)) (c_eval (gmfrFix dim) σ) :=
    readsAt_embedU_fresh dim 1 (!(!v)) (BaseUCom.X 2) n12 _
      (readsAt_X_flip dim 1 (!v) _
        (readsAt_embedU_comm dim 1 (!v) _
            (proj_comm_crz dim 1 0 1 h1 h0 h1 (by omega) (!v) _) _
          (readsAt_X_flip dim 1 v σ h)))
  rwa [Bool.not_not] at step

/-- …and at the MEASURED wire `2` it clears the carry — this is `hF` of
    `zeroAt_release_cell`, and the only place the correction's `X(2)` is used. -/
theorem gmfrFix_release (dim : Nat) (h0 : (0:Nat) < dim) (h1 : (1:Nat) < dim) (h2 : (2:Nat) < dim)
    (σ : DensityMat dim) (h : OneAt dim 2 σ) : ZeroAt dim 2 (c_eval (gmfrFix dim) σ) := by
  have n21 : (2:Nat) ≠ 1 := by omega
  exact zeroAt_X_of_oneAt dim 2 _
    (readsAt_embedU_fresh dim 2 true (BaseUCom.X 1) n21 _
      (readsAt_embedU_comm dim 2 true _
          (proj_comm_crz dim 2 0 1 h2 h0 h1 (by omega) true _) _
        (readsAt_embedU_fresh dim 2 true (BaseUCom.X 1) n21 σ h)))

/-! ### §15e The driver: §12b's `specTriple_of_basis_support`

The channel is not unitary, so `specTriple_of_basis_relabel` does not apply: the output is a
mixture over the two measurement outcomes and the record wire `CB` carries the outcome.  What
holds is `satisfiesWriter`'s one-sided support on the band the `ensures` names, which is
`satisfiesWriter_of_support`. -/

/-! ### §15f The row -/

set_option maxHeartbeats 1000000 in
/-- **`gidneyMeasFirstRev` MEETS ITS `ensures`.**

The `assumes` is a five-wire basis band; the channel measures wire `2` and feeds the outcome back
through `X(1); CZ(0,1); X(1); X(2)`.  Wires `0`,`1`,`3`,`4` are carried by `ReadsAt` — the two
`CNOT`s relabel them, `H(2)` and both measurements are transparent to them, and the correction's
`CZ` is diagonal (`proj_comm_crz`).  Wire `2` is the RELEASE and is `zeroAt_release_cell`, whose
clean-slot hypothesis is exactly what `5 ≤ cb` buys. -/
theorem gidneyMeasFirstRev_correct (F : Nat) (c : Ctx) (dim CB : Nat)
    (hdim : 5 ≤ dim) (hCB : CB + 1 ≤ dim) (hcb : 5 ≤ CB) :
    specTriple maGidneyMeasFirstRevReq maDefs (F+7) c dim (gmfrCom dim CB) := by
  have d0 : (0:Nat) < dim := by omega
  have d1 : (1:Nat) < dim := by omega
  have d2 : (2:Nat) < dim := by omega
  have d3 : (3:Nat) < dim := by omega
  have d4 : (4:Nat) < dim := by omega
  have dCB : CB < dim := by omega
  refine specTriple_of_basis_support maGidneyMeasFirstRevReq maDefs (F+7) c dim _ _ _
    gidneyMeasFirstRev_assumes gidneyMeasFirstRev_ensures rfl ?_
  rw [gidneyMeasFirstRev_binders]
  intro xv _hxv
  simp only [underBinders]
  set cc := c.withVar "x" ((xv : Nat) : ℂ) with hcc
  have hlx : cc.lookupVar "x" = ((xv : Nat) : ℂ) := by rw [hcc]; rfl
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((xv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hV : toN (SExpr.evalF maDefs (F+7) cc (SExpr.app "vMFirst" [SExpr.var "x"]))
      = vMFirstNat xv :=
    valN_toN (ma_vMFirst_value F cc (SExpr.var "x") xv (hvx (F+6)))
  have hwir := gidneyFirst_wires maDefs (F+7) cc
  have hin : basisOf maDefs (F+7) cc
      (Writer.ketE (SExpr.var "x") (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)))
      (fun _ => false) = writeBits [0,1,2,3,4] xv (fun _ => false) := by
    simp only [basisOf, hwir, valN_toN (hvx (F+7))]
  rw [hin, writer_ketE_is_padBand, hwir, hV]
  -- the input assignment, read back
  set g : BasisFn := writeBits [0,1,2,3,4] xv (fun _ => false) with hg
  have g0 : g 0 = Nat.testBit xv 0 := wb5_0 xv
  have g1 : g 1 = Nat.testBit xv 1 := wb5_1 xv
  have g2 : g 2 = Nat.testBit xv 2 := wb5_2 xv
  have g3 : g 3 = Nat.testBit xv 3 := wb5_3 xv
  have g4 : g 4 = Nat.testBit xv 4 := wb5_4 xv
  have gCB : g CB = false := wb5_hi xv CB hcb
  -- the two CNOTs relabel
  set f1 : BasisFn := update g 4 (xor (g 4) (g 2)) with hf1
  set f2 : BasisFn := update f1 3 (xor (f1 3) (f1 2)) with hf2
  have e20 : f2 0 = Nat.testBit xv 0 := by simp only [hf2, hf1, update]; simp [g0]
  have e21 : f2 1 = Nat.testBit xv 1 := by simp only [hf2, hf1, update]; simp [g1]
  have e23 : f2 3 = (Nat.testBit xv 3 ^^ Nat.testBit xv 2) := by
    simp only [hf2, hf1, update]; simp [g2, g3]
  have e24 : f2 4 = (Nat.testBit xv 4 ^^ Nat.testBit xv 2) := by
    simp only [hf2, hf1, update]; simp [g2, g4]
  have e2CB : f2 CB = false := by
    have n3 : ¬ (CB = 3) := by omega
    have n4 : ¬ (CB = 4) := by omega
    simp only [hf2, hf1, update]
    simp [n3, n4, gCB]
  have hc1 : c_eval (Com.embedU (BaseUCom.CNOT 2 4)) (pureOf dim g) = pureOf dim f1 :=
    c_eval_cx_basis dim 2 4 d2 d4 (by omega) g
  have hc2 : c_eval (Com.embedU (BaseUCom.CNOT 2 3)) (pureOf dim f1) = pureOf dim f2 :=
    c_eval_cx_basis dim 2 3 d2 d3 (by omega) f1
  -- so the whole channel is the RELEASE PAIR run on `H(2)` applied to a pure basis state
  have hCeval : c_eval (gmfrCom dim CB) (pureOf dim g)
      = c_eval (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
                  (Com.meas CB (gmfrFix dim) Com.cskip))
          (c_eval (Com.embedU (BaseUCom.H 2)) (pureOf dim f2)) := by
    show c_eval _ (c_eval (Com.embedU (BaseUCom.H 2))
      (c_eval (Com.embedU (BaseUCom.CNOT 2 3))
        (c_eval (Com.embedU (BaseUCom.CNOT 2 4)) (pureOf dim g)))) = _
    rw [hc1, hc2]
  rw [hCeval]
  set ρH : DensityMat dim := c_eval (Com.embedU (BaseUCom.H 2)) (pureOf dim f2) with hρH
  -- the record slot is clean, which is what `5 ≤ cb` buys
  have hclean : ZeroAt dim CB ρH := by
    have hb : ReadsAt dim CB (f2 CB) (pureOf dim f2) := readsAt_pureOf dim CB f2 dCB
    rw [e2CB] at hb
    have nCB2 : CB ≠ 2 := by omega
    exact readsAt_embedU_fresh dim CB false (BaseUCom.H 2) nCB2 _ hb
  -- the RELEASE — wire 2 comes back to |0⟩
  have hrel : ZeroAt dim 2
      (c_eval (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
                (Com.meas CB (gmfrFix dim) Com.cskip)) ρH) :=
    zeroAt_release_cell dim 2 CB (by omega) (gmfrFix dim)
      (fun σ hσ => gmfrFix_release dim d0 d1 d2 σ hσ) ρH hclean
  -- the four DATA wires ride through untouched
  have hdata : ∀ w : Nat, w < dim → w ≠ 2 → w ≠ CB →
      (∀ σ : DensityMat dim, ReadsAt dim w (f2 w) σ →
         ReadsAt dim w (f2 w) (c_eval (gmfrFix dim) σ)) →
      ReadsAt dim w (f2 w)
        (c_eval (Com.useq (Com.meas 2 (Com.embedU (BaseUCom.X CB)) Com.cskip)
                  (Com.meas CB (gmfrFix dim) Com.cskip)) ρH) := by
    intro w hw hw2 hwCB hfix
    refine readsAt_meas dim w CB (f2 w) hwCB _ _ hfix (readsAt_cskip dim w (f2 w)) _ ?_
    refine readsAt_meas dim w 2 (f2 w) hw2 _ _
      (fun σ hσ => readsAt_embedU_fresh dim w (f2 w) (BaseUCom.X CB) hwCB σ hσ)
      (readsAt_cskip dim w (f2 w)) _ ?_
    exact readsAt_embedU_fresh dim w (f2 w) (BaseUCom.H 2) hw2 _ (readsAt_pureOf dim w f2 hw)
  have h0' := hdata 0 d0 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_off dim 0 (f2 0) d0 d0 d1 (by omega) (by omega) σ hσ)
  have h1' := hdata 1 d1 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_one dim (f2 1) d0 d1 σ hσ)
  have h3' := hdata 3 d3 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_off dim 3 (f2 3) d3 d0 d1 (by omega) (by omega) σ hσ)
  have h4' := hdata 4 d4 (by omega) (by omega)
    (fun σ hσ => gmfrFix_reads_off dim 4 (f2 4) d4 d0 d1 (by omega) (by omega) σ hσ)
  -- …and that is the band, cell by cell
  refine padBand_support dim [0,1,2,3,4] _ _ ?_
  intro p hp
  simp only [List.zipIdx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · show proj 0 dim (Nat.testBit (vMFirstNat xv) 0) * _ = _
    rw [vMFirst_bit0, ← e20]; exact h0'
  · show proj 1 dim (Nat.testBit (vMFirstNat xv) 1) * _ = _
    rw [vMFirst_bit1, ← e21]; exact h1'
  · show proj 2 dim (Nat.testBit (vMFirstNat xv) 2) * _ = _
    rw [vMFirst_bit2]; exact hrel
  · show proj 3 dim (Nat.testBit (vMFirstNat xv) 3) * _ = _
    rw [vMFirst_bit3, ← e23]; exact h3'
  · show proj 4 dim (Nat.testBit (vMFirstNat xv) 4) * _ = _
    rw [vMFirst_bit4, ← e24]; exact h4'

/-- **THE TWO HALVES MEET** — the circuit is not named here; it is whatever the CORPUS
    lowers to, and the spec is whatever the CORPUS parses. -/
theorem gidneyMeasFirstRev_meets_its_spec (F : Nat) (c : Ctx) (dim CB : Nat)
    (hdim : 5 ≤ dim) (hCB : CB + 1 ≤ dim) (hcb : 5 ≤ CB) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", CB)]
            (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
              [] dim [("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasFirstRevReq maDefs (F+7) c dim C := by
  rw [gidneyMeasFirstRev_lower_zero] at hC
  cases hC
  exact gidneyMeasFirstRev_correct F c dim CB hdim hCB hcb

/-- **THE ANTI-VACUITY WITNESS**, at `dim = 6`, `cb = 5` — and the lowering is SUPPLIED by
`gidneyMeasFirstRev_lower_zero` rather than assumed, so the row is a theorem about the circuit the file really
parses to, not about a hand-built `Com`.

`dim = 6` / `cb = 5` is the SMALLEST point admitted by the `requires` (`5 ≤ dim`, `cb + 1 ≤ dim`,
`5 ≤ cb`), and it is NOT degenerate: all five data wires `0..4` exist and are distinct from the
record wire `5`, so the `CX(2,4)`, `CX(2,3)`, the `H(2)`/measure and BOTH branches of the
feed-forward really run.  There is no loop in this gadget, so there is no empty-range failure mode;
what a degenerate point would look like here is `cb < 5`, where the record slot COLLIDES with a data
wire — and that is exactly the case `5 ≤ cb` excludes and the case the row cannot be proved at. -/
theorem gidneyMeasFirstRev_row_is_satisfiable (F : Nat) (c : Ctx) :
    ∃ C : BaseCom 6,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("cb", 5)]
          (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
            [] 6 [("cb", 5)] 0 = some C
      ∧ specTriple maGidneyMeasFirstRevReq maDefs (F+7) c 6 C :=
  ⟨_, gidneyMeasFirstRev_lower_zero 6 5, gidneyMeasFirstRev_correct F c 6 5 (by omega) (by omega) (by omega)⟩

/-! ### §15g The controls -/

/-- CONTROL 1 — **the `ensures` is not the identity**, so the row is not a claim about a no-op.
    `x = 4` is `|00100⟩`: the carry bit is SET, so both `CX`s fire and the release really clears
    wire `2`.  `24 = 0b11000`. -/
theorem vMFirstNat_is_not_the_identity : vMFirstNat 4 = 24 := by decide

/-- CONTROL 2 — **`5 ≤ cb` IS LOAD-BEARING, NOT DECORATION.**  `zeroAt_release_cell` needs the
    record slot to start at `|0⟩`; the `assumes` band writes `x`'s bits over wires `0..4`, so at
    `cb = 2` the slot carries `x`'s bit `2` and is DIRTY on exactly the inputs the gadget exists to
    uncompute.  Here is that dirty slot, at the `x = 4` of CONTROL 1. -/
theorem gidneyMeasFirstRev_slot_is_dirty_below_five :
    writeBits [0,1,2,3,4] 4 (fun _ => false) 2 = true := by
  rw [wb5_2 4]; decide

/-- CONTROL 3 — the band the `ensures` names really is the five data wires, and the record wire
    of the witness (`5`) is OUTSIDE it. -/
theorem gidneyMeasFirstRev_band_is_five_wires (de : DefEnv) (F : Nat) (c : Ctx) :
    Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)) = [0,1,2,3,4] :=
  gidneyFirst_wires de F c

/-! ## §16 `measANDNRelease` — the release cell as an explicit mixture

```
gadget measANDNRelease[q: anc+1, c: s+1](r, tgt, anc, s):
  H(anc)
  measure anc ↦ c[s]
  when c[s]: X(tgt); CZ(r, tgt); X(tgt); X(anc)
ensures {{ |relV(anc, x)⟩_q[0, anc+1) }}
```

The release cell with its wires left FREE — §13/§14/§15 are the three places the reverse sweep
instantiates it, and this block is the shape they all are.  It is the one of the four whose row
NAMES the mixture: §16f's driver hands the row an `∃ σ`, `marCell_channel` supplies the two-term
`mxInto_chan_mixture` output as that `σ`, and `measANDNRelease_output_is_not_pure` then PROVES that
no `pureOf` equals it — so `specTriple_of_basis_relabel` and `specTriple_of_range_row` are both
unusable here as a matter of fact, not of convenience.

`anc < s` is the block's `requires` and it is what makes the record slot start CLEAR;
`mxInto_chan_mixture`'s `f s = false` is exactly that, and without it the record write would cancel
against an already-set slot and the reset would never fire. -/

/-! ### §16b the lowered release cell, and the `rfl` pin that says it is the file's -/

/-- `H anc ⨾ measure anc ↦ c[s] ⨾ when c[s]: (X tgt ⨾ CZ r tgt ⨾ X tgt ⨾ X anc)`, lowered.
    `Parser.parseBlock` RIGHT-folds a statement list, so the four-statement `when` body is
    `X ⨾ (CZ ⨾ (X ⨾ X))` — NOT `mxIntoCell`'s `(X ⨾ CZ ⨾ X) ⨾ X`.  The two associations are
    the SAME channel, and §16d crosses between them by `rfl` at `c_eval`. -/
noncomputable def marCell (dim r t a s : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H a))
    (Com.useq (Com.meas a (Com.embedU (BaseUCom.X s)) Com.cskip)
      (Com.meas s
        (Com.useq (Com.embedU (BaseUCom.X t))
          (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz r t
              (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
            (Com.useq (Com.embedU (BaseUCom.X t)) (Com.embedU (BaseUCom.X a)))))
        Com.cskip))

theorem measANDNRelease_lower (dim off R T A S : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("r",R),("tgt",T),("anc",A),("s",S)]
        (Circ.call "measANDNRelease"
          [GExpr.var "r", GExpr.var "tgt", GExpr.var "anc", GExpr.var "s"] MapExpr.idM)).toBaseCom
          [] dim [("r",R),("tgt",T),("anc",A),("s",S)] off
      = some (marCell dim (off+R) (off+T) (off+A) S) := rfl

/-! ### §16c the pins of the spec half -/

theorem measANDNRelease_binders : maMeasANDNReleaseReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (.var "anc") (.lit 1))))] := rfl

theorem measANDNRelease_assumes : maMeasANDNReleaseReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (.var "anc") (.lit 1)))) } := rfl

theorem measANDNRelease_ensures : maMeasANDNReleaseReq.ensures
    = some { ket := .w (.ketE (.app "relV" [.var "anc", .var "x"])
        (.range .q (.lit 0) (SExpr.add (.var "anc") (.lit 1)))) } := rfl

/-! ### §16d the channel — a two-term mixture, borrowed whole from `mxInto_chan_mixture` -/

theorem marFix_toBaseCom0 (dim R T : Nat) :
    (maFix (GExpr.lit R) (GExpr.lit T)).toBaseCom [] dim [] 0
      = some (Com.useq (Com.embedU (BaseUCom.X T))
          (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz R T
              (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
            (Com.embedU (BaseUCom.X T)))) := by
  rw [maFix_toBaseCom]
  simp only [Nat.zero_add]
  rfl

/-- the classical fixup `X t ; CZ r t ; X t` is INERT on a scalar multiple of a basis state —
    `mxInto_chan_mixture`'s only demand on it. -/
theorem marFix_inert (dim R T : Nat) (hR : R < dim) (hT : T < dim) (hRT : R ≠ T)
    (z : ℂ) (g : Nat → Bool) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X T))
              (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz R T
                  (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
                (Com.embedU (BaseUCom.X T))) : BaseCom dim)
        (z • pureOf dim g)
      = z • pureOf dim g :=
  maFix_fixes_smul_pureOf dim [] [] 0 (GExpr.lit R) (GExpr.lit T)
    (by simpa using hR) (by simpa using hT) hRT _ (marFix_toBaseCom0 dim R T) z g

/-- **THE CELL'S CHANNEL, EXACTLY.**  The `:=` is the ASSOCIATION BRIDGE: the corpus's
    right-folded `when` body and `mxIntoCell`'s left-folded one are DEFEQ at `c_eval`. -/
theorem marCell_channel (dim R T A S : Nat)
    (hR : R < dim) (hT : T < dim) (hRT : R ≠ T)
    (hA : A < dim) (hS : S < dim) (hAS : A ≠ S)
    (f : Nat → Bool) (hf : f S = false) :
    c_eval (marCell dim R T A S) (pureOf dim f)
      = ((1:ℂ)/2) • pureOf dim (update (update f A false) S true)
        + ((1:ℂ)/2) • pureOf dim (update f A false) :=
  mxInto_chan_mixture dim A S hA hS hAS
    (Com.useq (Com.embedU (BaseUCom.X T))
      (Com.useq (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz R T
          (-(Real.pi / (2:ℝ) ^ (0:Nat)))))
        (Com.embedU (BaseUCom.X T))))
    (marFix_inert dim R T hR hT hRT) f hf


/-! **THE `bandMix` READING OF THIS CELL IS DELIBERATELY *NOT* RESTATED IN LEAN.**  The mixture
above is exactly `FormalRV.Examples.MeasAdder.Spec.bandMix dim S 1 (update f A false)` — the MeasAdder layer's own name
for a ONE-slot record mixture, peeled at slot `s` — so this row's output is the `n = 1` cell of the
`measAdder_S` ledger, not a new shape, and `FormalRV.Examples.MeasAdder.Spec.bandMix_succ_low` composes it.  Saying that
here would drag `FormalRV.Examples.MeasAdder.Spec` (and behind it `ExH_QFT` and the Born rail) into
this lane's import closure for one corollary that unfolds by `bandMix_zero` + `add_comm`.  The fact
belongs on the MeasAdder side of the boundary; `marCell_channel` above is the interface it needs,
and it is stated in the two-term form that side already consumes. -/

/-! ### §16e the two facts a mixture owes that a pure state does not -/

/-- `outer_conjTranspose` is RANK-ONE.  A `bandMix`/two-term mixture is not a `v * vᴴ`, so
    `satisfiesWriter_of_support`'s `hσ` needs this instead. -/
theorem mix2_conjTranspose (dim : Nat) (g h : BasisFn) :
    (((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h)ᴴ
      = ((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h := by
  have hs : star ((1:ℂ)/2) = ((1:ℂ)/2) := by simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hs,
    show (pureOf dim g)ᴴ = pureOf dim g from outer_conjTranspose _,
    show (pureOf dim h)ᴴ = pureOf dim h from outer_conjTranspose _]

/-- …and the writer's projector distributes over the mixture. -/
theorem mix2_proj (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (w : Writer)
    (g h : BasisFn)
    (hg : Writer.proj de fuel c dim w * pureOf dim g = pureOf dim g)
    (hh : Writer.proj de fuel c dim w * pureOf dim h = pureOf dim h) :
    Writer.proj de fuel c dim w * (((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h)
      = ((1:ℂ)/2) • pureOf dim g + ((1:ℂ)/2) • pureOf dim h := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hg, hh]

/-! ### §16f the driver — §4's `specTriple_of_basis_relabel`, with the output free to be mixed

`specTriple_of_basis_relabel` (Rail §4) and `specTriple_of_range_row` (Rail §9d) BOTH end in
`c_eval C ρin = pureOf dim (act c')`, and `mxInto_output_not_pureOf` proves NO `pureOf` equals a
release cell's output.  So neither driver can carry a measuring row: what a MIXTURE owes is the
`satisfiesWriter` support fact directly.  The `∃ σ` is pinned by its third conjunct, so it
cannot be met vacuously. -/
theorem specTriple_of_basis_mixture
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre post : Writer)
    (hA : b.assumes = some { ket := .w pre })
    (hE : b.ensures = some { ket := .w post })
    (hpre : isBasisWriter pre = true)
    (hrun : underBinders de fuel b.binders c (fun c' =>
        ∃ σ : DensityMat dim,
          σᴴ = σ
          ∧ Writer.proj de fuel c' dim post * σ = σ
          ∧ c_eval C (pureOf dim (basisOf de fuel c' pre (fun _ => false))) = σ)) :
    specTriple b de fuel c dim C := by
  unfold specTriple
  refine underBinders_mp1 de fuel b.binders c _ _ ?_ hrun
  intro c' hc'
  obtain ⟨σ, hσ, hp, hch⟩ := hc'
  rw [hA, hE]
  simp only [Assertion.asWriter, Assertion.toVec]
  rw [toVec_of_isBasis _ _ _ _ _ hpre]
  show satisfiesWriter de fuel c' dim post (c_eval C (pureOf dim _))
  rw [hch]
  exact satisfiesWriter_of_support _ _ _ _ _ _ hσ hp

/-! ### §16g the ensures cells — both branches of the mixture read the same band -/

theorem mar_cells (F : Nat) (cc : Ctx) (dim A jx : Nat)
    (hW : SExpr.evalF maDefs (F+2) cc (SExpr.add (SExpr.var "anc") (SExpr.lit 1))
            = ((A+1 : Nat) : ℂ))
    (hVal : SExpr.evalF maDefs (F+2) cc (SExpr.app "relV" [SExpr.var "anc", SExpr.var "x"])
            = ((relNat A jx : Nat) : ℂ))
    (hAd : A < dim) (g : BasisFn)
    (hg : ∀ k, k < A + 1 →
        g k = update (writeBits (List.range (A+1)) jx (fun _ => false)) A false k) :
    ∀ p ∈ writerCells maDefs (F+2) cc
        (Writer.ketE (SExpr.app "relV" [SExpr.var "anc", SExpr.var "x"])
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.var "anc") (SExpr.lit 1)))),
      p.1 < dim ∧ g p.1 = p.2 := by
  intro p hp
  obtain ⟨hlt, hval⟩ :=
    writerCells_range_mem maDefs (F+2) cc _ _ (A+1) (relNat A jx) hW hVal p hp
  refine ⟨by omega, ?_⟩
  rw [hg p.1 hlt, hval]
  by_cases hpa : p.1 = A
  · subst hpa
    rw [update_eq, relNat_bit_self]
  · rw [update_neq _ _ _ _ hpa, writeBits_range, if_pos hlt, relNat_bit_other _ _ _ hpa]

/-! ### §16h The row -/

set_option maxHeartbeats 1000000 in
theorem measANDNRelease_correct (F : Nat) (c : Ctx) (dim R T A S : Nat)
    (hancC : c.lookupVar "anc" = (A : ℂ))
    (hRA : R < A) (hTA : T < A) (hRT : R ≠ T)
    (hAd : A < dim) (hSd : S < dim) (hAS : A < S) :
    specTriple maMeasANDNReleaseReq maDefs (F+2) c dim (marCell dim R T A S) := by
  refine specTriple_of_basis_mixture maMeasANDNReleaseReq maDefs (F+2) c dim _ _ _
    measANDNRelease_assumes measANDNRelease_ensures rfl ?_
  rw [measANDNRelease_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hlanc : cc.lookupVar "anc" = (A : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hancC
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hva : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "anc") = (A : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlanc
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.add (.var "anc") (.lit 1))
      = ((A+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ A 1 (hva f) (evalF_lit_any _ _ _ _)
  have hVal : SExpr.evalF maDefs (F+2) cc (SExpr.app "relV" [.var "anc", .var "x"])
      = ((relNat A jx : Nat) : ℂ) :=
    ma_relV_value F cc (.var "anc") (.var "x") A jx (hva (F+1)) (hvx (F+1))
  set f0 : BasisFn := writeBits (List.range (A+1)) jx (fun _ => false) with hf0
  -- the record slot lies ABOVE the band, so it starts CLEAR — this is `anc < s` being spent.
  have hfS : f0 S = false := by
    rw [hf0, writeBits_range, if_neg (by omega)]
  have hbasis : basisOf maDefs (F+2) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (.var "anc") (.lit 1))))
      (fun _ => false) = f0 := by
    simp only [basisOf, wires_range_zero maDefs (F+2) cc _ (A+1) (hW (F+2)),
      valN_toN (hvx (F+2)), hf0]
  refine ⟨((1:ℂ)/2) • pureOf dim (update (update f0 A false) S true)
            + ((1:ℂ)/2) • pureOf dim (update f0 A false), mix2_conjTranspose dim _ _, ?_, ?_⟩
  · refine mix2_proj maDefs (F+2) cc dim _ _ _ ?_ ?_
    · exact writer_proj_support maDefs (F+2) cc dim _ rfl _
        (mar_cells F cc dim A jx (hW (F+2)) hVal hAd _
          (fun k hk => by rw [update_neq _ _ _ _ (by omega : k ≠ S)]))
    · exact writer_proj_support maDefs (F+2) cc dim _ rfl _
        (mar_cells F cc dim A jx (hW (F+2)) hVal hAd _ (fun _ _ => rfl))
  · rw [hbasis]
    exact marCell_channel dim R T A S (by omega) (by omega) hRT hAd hSd (by omega) f0 hfS

/-! ### §16i The anti-vacuity witness — at the smallest non-degenerate parameter point

`r < anc ∧ tgt < anc ∧ r ≠ tgt` needs TWO distinct wires strictly below `anc`, so `anc ≥ 2`;
`anc < s` then forces `s ≥ 3` and `s < dim` forces `dim ≥ 4`.  ⇒ `(r,tgt,anc,s,dim) = (0,1,2,3,4)`
is the SMALLEST point the `requires` admits at all, and every cell of the gadget is live there:
the band `q[0,3)` is three real wires, the `CZ` runs on two DISTINCT in-band wires `0`/`1`, the
measured ancilla `2` is inside the band, and the record slot `3` is a real wire outside it.
The `∀ x < 2^(anc+1) = 8` prefix ranges over EIGHT basis inputs, so no branch is empty.
The lowering is SUPPLIED by `measANDNRelease_lower`, not assumed. -/
theorem measANDNRelease_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("r",0),("tgt",1),("anc",2),("s",3)]
          (Circ.call "measANDNRelease"
            [GExpr.var "r", GExpr.var "tgt", GExpr.var "anc", GExpr.var "s"]
            MapExpr.idM)).toBaseCom [] 4 [("r",0),("tgt",1),("anc",2),("s",3)] 0 = some C
      ∧ specTriple maMeasANDNReleaseReq maDefs (F+2)
          { vars := [("anc", ((2:Nat) : ℂ))] } 4 C := by
  refine ⟨_, measANDNRelease_lower 4 0 0 1 2 3, ?_⟩
  exact measANDNRelease_correct F _ 4 0 1 2 3 (by simp [Ctx.lookupVar])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **THE TWO HALVES MEET** — the circuit is whatever the CORPUS lowers to. -/
theorem measANDNRelease_meets_its_spec (F : Nat) (c : Ctx) (dim R T A S : Nat)
    (hancC : c.lookupVar "anc" = (A : ℂ))
    (hRA : R < A) (hTA : T < A) (hRT : R ≠ T)
    (hAd : A < dim) (hSd : S < dim) (hAS : A < S)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("r",R),("tgt",T),("anc",A),("s",S)]
            (Circ.call "measANDNRelease"
              [GExpr.var "r", GExpr.var "tgt", GExpr.var "anc", GExpr.var "s"]
              MapExpr.idM)).toBaseCom [] dim [("r",R),("tgt",T),("anc",A),("s",S)] 0 = some C) :
    specTriple maMeasANDNReleaseReq maDefs (F+2) c dim C := by
  rw [measANDNRelease_lower] at hC
  cases hC
  simpa using measANDNRelease_correct F c dim R T A S hancC hRA hTA hRT hAd hSd hAS

/-- …AND THE PARAMETER POINT REALLY IS ADMITTED BY THE PARSED `requires`.  Without this the
    witness above could sit outside the block's own precondition and prove nothing about it
    (`unsatisfiable-hypothesis-passes-every-gate`). -/
theorem measANDNRelease_requires_is_satisfiable (F : Nat) :
    maMeasANDNReleaseReq.pre maDefs (F+2)
      { vars := [("dim", ((4:Nat) : ℂ)), ("r", ((0:Nat) : ℂ)), ("tgt", ((1:Nat) : ℂ)),
                 ("anc", ((2:Nat) : ℂ)), ("s", ((3:Nat) : ℂ))] } := by
  intro j _hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI]

/-- **WHY §16f HAD TO EXIST.**  The cell's output is a MIXTURE: no `pureOf` equals it, so
    Rail §4's `specTriple_of_basis_relabel` and §9d's `specTriple_of_range_row` — whose last
    hypothesis is `c_eval C ρin = pureOf dim (act c')` — are BOTH unusable here, not merely
    inconvenient.  ⇒ this row could not have been a copy of the twelve above it. -/
theorem measANDNRelease_output_is_not_pure (dim R T A S : Nat)
    (hR : R < dim) (hT : T < dim) (hRT : R ≠ T) (hA : A < dim) (hS : S < dim) (hAS : A ≠ S)
    (f : Nat → Bool) (hf : f S = false) (g : Nat → Bool) :
    c_eval (marCell dim R T A S) (pureOf dim f) ≠ pureOf dim g := by
  rw [marCell_channel dim R T A S hR hT hRT hA hS hAS f hf]
  exact FormalRV.Examples.MeasAdder.Spec.mxInto_output_not_pureOf dim A S hS hAS f hf g

end FormalRV.Examples.MeasAdder
