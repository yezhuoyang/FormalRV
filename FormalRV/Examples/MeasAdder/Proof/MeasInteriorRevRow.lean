import FormalRV.Examples.MeasAdder.Proof.MeasLastRevRow

/-!
# MeasAdder rows: the gidneyMeasInteriorRev row

This part proves the interior release cell's row `gidneyMeasInteriorRev_correct`. It reads the
`define` `vMInt` as `vMIntNat`, transports the reading `proj w dim v * σ = σ` through the gadget's
gates (`rd_embedU_fresh`, `rd_crz`, `rd_fix`, `rd_rel`), gives the two halves of the gadget as
`BaseCom`s (`fixCom`, `relCom`), and pins the lowering `mIntRev_lower`.
`gidneyMeasInteriorRev_row_is_satisfiable` and `mIntRev_witness_meets_the_requires` are the
anti-vacuity witness and the check on its `requires`.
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

/-! ## §14 `gidneyMeasInteriorRev` — the interior release cell

```
gadget gidneyMeasInteriorRev[q: 3*i+5, c: cb+1](i, cb):
  CX(3*i+2, 3*(i+1)+1)
  CX(3*i+2, 3*(i+1))
  CX(3*(i-1)+2, 3*i+2)
  H(3*i+2)
  measure 3*i+2 ↦ c[cb]
  when c[cb]: X(3*i+1); CZ(3*i, 3*i+1); X(3*i+1); X(3*i+2)
ensures {{ |vMInt(i, x)⟩_q[0, 3*i+5) }}
```

§13 is this gadget's LAST-cell sibling: one prefix `CX` there, THREE here, and the same release
tail.  The two rows do NOT share a proof shape, and that is deliberate — §13 evaluates the
release to an explicit two-term mixture (`mxInto_chan_mixture`) and then supports each leg, while
this one never names the mixture at all: it transports a per-wire READING through the whole tail
(§14c) and hands §12b one support fact per wire of the band.  The second route is the one that
scales to a band whose width is symbolic, which is why it is here and not there.

`1 ≤ i` is the block's `requires`, and it is what stops `3*(i-1)+2` from collapsing onto its own
target by MONUS — at `i = 0` the third prefix gate would be the self-loop `CX(2,2)`
(`gidney-adder-n1-emits-cx-self-loop`). -/

/-! ### §14a The parsed shapes, pinned -/

theorem mIntRev_binders : maGidneyMeasInteriorRevReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))] := rfl

theorem mIntRev_assumes : maGidneyMeasInteriorRevReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

theorem mIntRev_ensures : maGidneyMeasInteriorRevReq.ensures
    = some { ket := .w (.ketE (.app "vMInt" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

/-! ### §14b The `define` table — `vMInt`, read

`vMInt` is the `define` no shipped row had needed before this one; `relV` is read once in §12a,
and the other four (`bit`/`flip`/`xorInto`/`cxV`) are already read by §5 and reused verbatim. -/

abbrev vMIntBody : SExpr :=
  SExpr.app "relV"
    [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.app "cxV"
       [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        SExpr.app "cxV"
          [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
           SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1)),
           SExpr.app "cxV"
             [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
              SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1),
              .var "x"]]]]

theorem vMInt_lookup : maDefs.find? (fun p => p.1 == "vMInt")
    = some ("vMInt", { params := ["i","x"], body := vMIntBody }) := rfl

/-- the Nat reading of the file's `vMInt` — pinned to the parse by `ma_vMInt_value`. -/
def vMIntNat (I x : Nat) : Nat :=
  relNat (3*I+2)
    (cxNat (3*(I-1)+2) (3*I+2)
      (cxNat (3*I+2) (3*(I+1))
        (cxNat (3*I+2) (3*(I+1)+1) x)))

theorem ma_vMInt_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vMInt" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vMIntBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vMInt_lookup]
  rfl

/-- `vMInt` IS the body of `gidneyMeasInteriorRev`, as arithmetic — the three prefix `CX`s
    and then the release of the carry wire.  Eight `.app` levels deep, exactly like `vInt`. -/
theorem ma_vMInt_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+7) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+7) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+8) c (SExpr.app "vMInt" [Ie, Xe]) = ((vMIntNat I x : Nat) : ℂ) := by
  rw [ma_vMInt_unfold (F+7) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 2 (e3i f) (evalF_lit_any _ _ _ _)
  have ei1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.add (.var "i") (.lit 1)) = ((I+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ I 1 (hvi f) (evalF_lit_any _ _ _ _)
  have eB' : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) = ((3*(I+1) : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 (I+1) (evalF_lit_any _ _ _ _) (ei1 f)
  have eB : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1))
      = ((3*(I+1)+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*(I+1)) 1 (eB' f) (evalF_lit_any _ _ _ _)
  have ei_1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.sub (.var "i") (.lit 1)) = ((I-1 : Nat) : ℂ) :=
    fun f => valN_sub _ _ _ _ _ I 1 (hvi f) (evalF_lit_any _ _ _ _) hI1
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*(I-1)) 2
      (evalF_mul_nat _ _ _ _ _ 3 (I-1) (evalF_lit_any _ _ _ _) (ei_1 f)) (evalF_lit_any _ _ _ _)
  -- innermost first: three `cxV`s, then the `relV`
  have h1 := ma_cxV_value F c' _ _ _ (3*I+2) (3*(I+1)+1) x
    (eA (F+3)) (eB (F+3)) (hvx (F+3))
  have h2 := ma_cxV_value (F+1) c' _ _ _ (3*I+2) (3*(I+1))
    (cxNat (3*I+2) (3*(I+1)+1) x) (eA (F+4)) (eB' (F+4)) h1
  have h3 := ma_cxV_value (F+2) c' _ _ _ (3*(I-1)+2) (3*I+2)
    (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) x)) (eC (F+5)) (eA (F+5)) h2
  exact ma_relV_value (F+5) c' _ _ (3*I+2) _ (eA (F+6)) h3

/-! ### §14c The reading calculus — `proj w dim v * σ = σ`, transported

`Grover.ZeroAt` is this at `v = false` and `FormalRV.Examples.MeasAdder.Ancilla.OneAt` at `v = true`; the row needs
it at an ARBITRARY bit, on every wire of a `3*i+5`-wide band, so it is stated once over `v`. -/

/-- a gate that does not touch `w` carries the reading. -/
theorem rd_embedU_fresh (dim w : Nat) (v : Bool) (u : BaseUCom dim)
    (hfr : BaseUCom.is_fresh w u) (ρ : DensityMat dim)
    (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (Com.embedU u) ρ = c_eval (Com.embedU u) ρ :=
  FormalRV.Examples.MeasAdder.Ancilla.projAt_conj_comm dim w v (uc_eval u)
    (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh w u hfr _) ρ h

/-- **`proj w` COMMUTES WITH A `controlled_Rz` AT *EVERY* WIRE, INCLUDING ITS TARGET.**
    `FormalRV.Examples.Grover.Spec.proj_comm_controlled_Rz` carries `q ≠ ct` and therefore cannot see the target wire —
    which is the one this gadget's `CZ(3*i, 3*i+1)` fixup needs.  Both matrices are DIAGONAL in the
    computational basis (each scales `f_to_vec f` by a scalar), and scalars commute. -/
theorem rd_proj_comm_crz (dim w cq ct : Nat) (hw : w < dim) (hcq : cq < dim) (hct : ct < dim)
    (hne : cq ≠ ct) (v : Bool) (lam : ℝ) :
    BaseUCom.proj w dim v * uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim) * BaseUCom.proj w dim v := by
  have hid : (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = FormalRV.SQIRPort.controlled_Rz cq ct lam := rfl
  rw [hid]
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim cq ct hcq hct hne lam f,
      Matrix.mul_smul, f_to_vec_proj dim w hw v f,
      Matrix.mul_assoc, f_to_vec_proj dim w hw v f,
      Matrix.mul_smul,
      FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim cq ct hcq hct hne lam f,
      smul_smul, smul_smul, mul_comm]

theorem rd_crz (dim w cq ct : Nat) (hw : w < dim) (hcq : cq < dim) (hct : ct < dim)
    (hne : cq ≠ ct) (v : Bool) (lam : ℝ) (ρ : DensityMat dim)
    (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v
        * c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ
      = c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ :=
  FormalRV.Examples.MeasAdder.Ancilla.projAt_conj_comm dim w v _
    (rd_proj_comm_crz dim w cq ct hw hcq hct hne v lam) ρ h

/-- `X` at the wire itself FLIPS the reading. -/
theorem rd_X_self (dim w : Nat) (v : Bool) (ρ : DensityMat dim)
    (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim (!v) * c_eval (Com.embedU (BaseUCom.X w) : BaseCom dim) ρ
      = c_eval (Com.embedU (BaseUCom.X w) : BaseCom dim) ρ := by
  have hs : BaseUCom.proj w dim (!v) * uc_eval (BaseUCom.X w : BaseUCom dim)
      = uc_eval (BaseUCom.X w : BaseUCom dim) * BaseUCom.proj w dim v := by
    have hx := FormalRV.Framework.proj_X_swap dim w (!v)
    rwa [Bool.not_not] at hx
  show BaseUCom.proj w dim (!v) * (uc_eval (BaseUCom.X w : BaseUCom dim) * ρ
      * (uc_eval (BaseUCom.X w : BaseUCom dim))ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs,
      Matrix.mul_assoc (uc_eval (BaseUCom.X w : BaseUCom dim)) (BaseUCom.proj w dim v) ρ, h]
  rfl

/-- a measurement at ANOTHER wire carries the reading, provided both branches do. -/
theorem rd_meas_other (dim w r : Nat) (v : Bool) (c1 c0 : BaseCom dim) (hwr : w ≠ r)
    (h1 : ∀ σ : DensityMat dim,
      BaseUCom.proj w dim v * σ = σ → BaseUCom.proj w dim v * c_eval c1 σ = c_eval c1 σ)
    (h0 : ∀ σ : DensityMat dim,
      BaseUCom.proj w dim v * σ = σ → BaseUCom.proj w dim v * c_eval c0 σ = c_eval c0 σ)
    (ρ : DensityMat dim) (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (Com.meas r c1 c0) ρ = c_eval (Com.meas r c1 c0) ρ := by
  show BaseUCom.proj w dim v
      * (c_eval c1 (BaseUCom.proj r dim true * ρ * (BaseUCom.proj r dim true)ᴴ)
          + c_eval c0 (BaseUCom.proj r dim false * ρ * (BaseUCom.proj r dim false)ᴴ)) = _
  rw [Matrix.mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact h1 _ (FormalRV.Examples.MeasAdder.Ancilla.projAt_conj_proj dim w r v true hwr ρ h)
  · exact h0 _ (FormalRV.Examples.MeasAdder.Ancilla.projAt_conj_proj dim w r v false hwr ρ h)

/-! ### §14d The gadget's two halves, as `BaseCom`s -/

/-- the fixup the record slot drives — `X(3i+1); CZ(3i,3i+1); X(3i+1); X(3i+2)`, lowered.
    `CZ` is `.ctrl a (.Rz b 0)`, so it lowers to the FIVE-GATE `controlled_Rz` sandwich; there is
    no `Z` in `BaseUCom` and no `Gate` arm for it. -/
noncomputable def fixCom (dim Q0 Q1 A : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X Q1))
    (Com.useq (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lam))
      (Com.useq (Com.embedU (BaseUCom.X Q1)) (Com.embedU (BaseUCom.X A))))

/-- the release tail — `H(qc); measure qc ↦ c[sl]; when c[sl]: fixup`. -/
noncomputable def relCom (dim Q0 Q1 A CB : Nat) (lam : ℝ) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.meas A (Com.embedU (BaseUCom.X CB)) Com.cskip)
      (Com.meas CB (fixCom dim Q0 Q1 A lam) Com.cskip))

/-- **THE FIXUP IS THE IDENTITY ON EVERY READING OFF THE CARRY WIRE.**
    The `X(Q1) … X(Q1)` pair flips the reading and flips it back, and the `CZ` between them is
    DIAGONAL, so it never disturbs either — which is exactly why the corpus can write the fixup as
    a phase correction and still claim a basis `ensures`. -/
theorem rd_fix (dim Q0 Q1 A w : Nat) (v : Bool) (lam : ℝ)
    (hw : w < dim) (hQ0 : Q0 < dim) (hQ1 : Q1 < dim) (hQ01 : Q0 ≠ Q1) (hwA : w ≠ A)
    (ρ : DensityMat dim) (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (fixCom dim Q0 Q1 A lam) ρ
      = c_eval (fixCom dim Q0 Q1 A lam) ρ := by
  show BaseUCom.proj w dim v
      * c_eval (Com.embedU (BaseUCom.X A))
          (c_eval (Com.embedU (BaseUCom.X Q1))
            (c_eval (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lam))
              (c_eval (Com.embedU (BaseUCom.X Q1)) ρ))) = _
  refine rd_embedU_fresh dim w v (BaseUCom.X A) hwA _ ?_
  by_cases hwQ1 : w = Q1
  · subst hwQ1
    have h1 := rd_X_self dim w v ρ h
    have h2 := rd_crz dim w Q0 w hw hQ0 hw hQ01 (!v) lam _ h1
    have h3 := rd_X_self dim w (!v) _ h2
    rwa [Bool.not_not] at h3
  · have h1 := rd_embedU_fresh dim w v (BaseUCom.X Q1) hwQ1 ρ h
    have h2 := rd_crz dim w Q0 Q1 hw hQ0 hQ1 hQ01 v lam _ h1
    exact rd_embedU_fresh dim w v (BaseUCom.X Q1) hwQ1 _ h2

/-- …and so is the whole release tail, at every wire other than the carry and the slot. -/
theorem rd_rel (dim Q0 Q1 A CB w : Nat) (v : Bool) (lam : ℝ)
    (hw : w < dim) (hQ0 : Q0 < dim) (hQ1 : Q1 < dim) (hQ01 : Q0 ≠ Q1)
    (hwA : w ≠ A) (hwCB : w ≠ CB)
    (ρ : DensityMat dim) (h : BaseUCom.proj w dim v * ρ = ρ) :
    BaseUCom.proj w dim v * c_eval (relCom dim Q0 Q1 A CB lam) ρ
      = c_eval (relCom dim Q0 Q1 A CB lam) ρ := by
  show BaseUCom.proj w dim v
      * c_eval (Com.meas CB (fixCom dim Q0 Q1 A lam) Com.cskip)
          (c_eval (Com.meas A (Com.embedU (BaseUCom.X CB)) Com.cskip)
            (c_eval (Com.embedU (BaseUCom.H A)) ρ)) = _
  have h0 := rd_embedU_fresh dim w v (BaseUCom.H A) hwA ρ h
  have h1 := rd_meas_other dim w A v (Com.embedU (BaseUCom.X CB)) Com.cskip hwA
    (fun σ hσ => rd_embedU_fresh dim w v (BaseUCom.X CB) hwCB σ hσ)
    (fun _ hσ => hσ) _ h0
  exact rd_meas_other dim w CB v (fixCom dim Q0 Q1 A lam) Com.cskip hwCB
    (fun σ hσ => rd_fix dim Q0 Q1 A w v lam hw hQ0 hQ1 hQ01 hwA σ hσ)
    (fun _ hσ => hσ) _ h1

/-- **THE CARRY WIRE IS RELEASED.**  `FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_cell` verbatim; the
    only thing this row owes is that THIS fixup clears a `|1⟩` carry, which is `X(A)` at the end
    with three carry-fresh gates before it. -/
theorem rd_rel_carry (dim Q0 Q1 A CB : Nat) (lam : ℝ)
    (hA : A < dim) (hQ0 : Q0 < dim) (hQ1 : Q1 < dim) (hQ01 : Q0 ≠ Q1)
    (hAQ1 : A ≠ Q1) (hACB : A ≠ CB)
    (ρ : DensityMat dim) (hρ : ZeroAt dim CB ρ) :
    ZeroAt dim A (c_eval (relCom dim Q0 Q1 A CB lam) ρ) := by
  have hF : ∀ σ : DensityMat dim, OneAt dim A σ →
      ZeroAt dim A (c_eval (fixCom dim Q0 Q1 A lam) σ) := by
    intro σ hσ
    have h1 : OneAt dim A (c_eval (Com.embedU (BaseUCom.X Q1) : BaseCom dim) σ) :=
      FormalRV.Examples.MeasAdder.Ancilla.oneAt_embedU_fresh dim A (BaseUCom.X Q1) hAQ1 σ hσ
    have h2 : OneAt dim A
        (c_eval (Com.embedU (BaseUCom.controlled_Rz Q0 Q1 lam) : BaseCom dim) _) :=
      rd_crz dim A Q0 Q1 hA hQ0 hQ1 hQ01 true lam _ h1
    exact FormalRV.Examples.MeasAdder.Ancilla.zeroAt_X_of_oneAt dim A _
      (FormalRV.Examples.MeasAdder.Ancilla.oneAt_embedU_fresh dim A (BaseUCom.X Q1) hAQ1 _ h2)
  exact FormalRV.Examples.MeasAdder.Ancilla.zeroAt_release_cell dim A CB hACB _ hF
    (c_eval (Com.embedU (BaseUCom.H A) : BaseCom dim) ρ)
    (FormalRV.QParamSpec.BasisZeroAt.zeroAt_embedU_fresh dim CB (BaseUCom.H A)
      (Ne.symm hACB) ρ hρ)

/-! ### §14e the ensures band, as a support obligation -/

/-- the `ketE` counterpart of `satisfiesWriter_ketConst_of_support` — a `|e⟩` band supports as soon
    as every one of its cells does.  `writer_proj_support` states this only at `pureOf`, and the
    output of a MEASURING gadget is not a `pureOf`. -/
theorem writer_ketE_support (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (e : SExpr) (band : Band) (σ : DensityMat dim)
    (hcell : ∀ p ∈ writerCells de fuel c (Writer.ketE e band),
      BaseUCom.proj p.1 dim p.2 * σ = σ) :
    Writer.proj de fuel c dim (Writer.ketE e band) * σ = σ := by
  rw [writer_ketE_is_padBand]
  refine padBand_support dim _ _ _ (fun p hp => ?_)
  exact hcell (p.1, Nat.testBit (toN (SExpr.evalF de fuel c e)) p.2)
    (by simp only [writerCells, List.mem_map]; exact ⟨p, hp, rfl⟩)

/-! ### §14f The cell values -/

/-- the three prefix `CX`s, as arithmetic. -/
def vM3 (I x : Nat) : Nat :=
  cxNat (3*(I-1)+2) (3*I+2) (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) x))

theorem vMIntNat_eq (I x : Nat) : vMIntNat I x = relNat (3*I+2) (vM3 I x) := rfl

theorem vMIntNat_bit_carry (I x : Nat) : Nat.testBit (vMIntNat I x) (3*I+2) = false := by
  rw [vMIntNat_eq, testBit_relNat, if_pos rfl]

theorem vMIntNat_bit_off (I x j : Nat) (hj : j ≠ 3*I+2) :
    Nat.testBit (vMIntNat I x) j = Nat.testBit (vM3 I x) j := by
  rw [vMIntNat_eq, testBit_relNat, if_neg hj]

/-! ### §14g The lowering, pinned by `rfl` -/

theorem mIntRev_lower (dim off I CB : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I), ("cb", CB)]
        (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("i", I), ("cb", CB)] off
      = some
        (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)+1))))
         (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)))))
          (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
           (relCom dim (off+(3*I)) (off+(3*I+1)) (off+(3*I+2)) CB
             (-(Real.pi / (2:ℝ)^(0:ℕ))))))) := rfl

/-! ### §14h The row -/

set_option maxHeartbeats 1000000 in
theorem gidneyMeasInteriorRev_correct (F : Nat) (c : Ctx) (dim I CB : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim)
    (hCB : 3*I+5 ≤ CB) (hCBd : CB < dim) :
    specTriple maGidneyMeasInteriorRevReq maDefs (F+8) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
       (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
         (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ))))))) := by
  refine specTriple_of_basis_support maGidneyMeasInteriorRevReq maDefs (F+8) c dim _ _ _
    mIntRev_assumes mIntRev_ensures rfl ?_
  rw [mIntRev_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `i` and `cb` are GADGET PARAMETERS, not spec binders: they survive `withVar "x"`.
  have hli : cc.lookupVar "i" = (I : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)) = ((3*I+5 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 5
      (evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)) (evalF_lit_any _ _ _ _)
  have hVe := ma_vMInt_value F cc (SExpr.var "i") (SExpr.var "x") I jx
    (hvi (F+7)) (hvx (F+7)) hI1
  have hin : basisOf maDefs (F+8) cc
      (Writer.ketE (SExpr.var "x")
        (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))
      (fun _ => false) = writeBits (List.range (3*I+5)) jx (fun _ => false) := by
    simp only [basisOf, wires_range_zero maDefs (F+8) cc _ (3*I+5) (hN (F+8)),
               valN_toN (hvx (F+8))]
  -- the residual `underBinders … []` is DEFINITIONALLY the body but `rw` cannot see through it.
  show Writer.proj maDefs (F+8) cc dim
      (Writer.ketE (SExpr.app "vMInt" [SExpr.var "i", SExpr.var "x"])
        (Band.range Space.q (SExpr.lit 0)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))))
      * c_eval _ (pureOf dim (basisOf maDefs (F+8) cc
          (Writer.ketE (SExpr.var "x")
            (Band.range Space.q (SExpr.lit 0)
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))))
          (fun _ => false)))
        = c_eval _ (pureOf dim (basisOf maDefs (F+8) cc
          (Writer.ketE (SExpr.var "x")
            (Band.range Space.q (SExpr.lit 0)
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))))
          (fun _ => false)))
  rw [hin]
  -- the three prefix `CX`s relabel the band write to `vM3`
  have s1 : update (writeBits (List.range (3*I+5)) jx (fun _ => false)) (3*(I+1)+1)
        (xor (writeBits (List.range (3*I+5)) jx (fun _ => false) (3*(I+1)+1))
             (writeBits (List.range (3*I+5)) jx (fun _ => false) (3*I+2)))
      = writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx) (fun _ => false) :=
    cxAct_band (3*I+5) (3*I+2) (3*(I+1)+1) jx (by omega) (by omega)
  have s2 : update (writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx)
          (fun _ => false)) (3*(I+1))
        (xor (writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx)
                (fun _ => false) (3*(I+1)))
             (writeBits (List.range (3*I+5)) (cxNat (3*I+2) (3*(I+1)+1) jx)
                (fun _ => false) (3*I+2)))
      = writeBits (List.range (3*I+5))
          (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx)) (fun _ => false) :=
    cxAct_band (3*I+5) (3*I+2) (3*(I+1)) _ (by omega) (by omega)
  have s3 : update (writeBits (List.range (3*I+5))
            (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx)) (fun _ => false)) (3*I+2)
        (xor (writeBits (List.range (3*I+5))
                (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx))
                (fun _ => false) (3*I+2))
             (writeBits (List.range (3*I+5))
                (cxNat (3*I+2) (3*(I+1)) (cxNat (3*I+2) (3*(I+1)+1) jx))
                (fun _ => false) (3*(I-1)+2)))
      = writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false) :=
    cxAct_band (3*I+5) (3*(I-1)+2) (3*I+2) _ (by omega) (by omega)
  have hchan :
      c_eval (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
       (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
         (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ)))))))
        (pureOf dim (writeBits (List.range (3*I+5)) jx (fun _ => false)))
      = c_eval (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ))))
          (pureOf dim (writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false))) := by
    show c_eval (relCom dim (3*I) (3*I+1) (3*I+2) CB (-(Real.pi / (2:ℝ)^(0:ℕ))))
        (c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
          (c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
            (c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
              (f_to_vec dim (writeBits (List.range (3*I+5)) jx (fun _ => false))
                * (f_to_vec dim (writeBits (List.range (3*I+5)) jx (fun _ => false)))ᴴ)))) = _
    rw [c_eval_cx_basis dim (3*I+2) (3*(I+1)+1) (by omega) (by omega) (by omega) _, s1,
        c_eval_cx_basis dim (3*I+2) (3*(I+1)) (by omega) (by omega) (by omega) _, s2,
        c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) _, s3]
    rfl
  rw [hchan]
  -- what is left is ONE support fact per wire of the `ensures` band
  refine writer_ketE_support maDefs (F+8) cc dim _ _ _ (fun p hp => ?_)
  obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+8) cc _ _ (3*I+5) (vMIntNat I jx)
    (hN (F+8)) hVe p hp
  have hG3 : ∀ w, w < 3*I+5 →
      writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false) w
        = Nat.testBit (vM3 I jx) w := by
    intro w hw; rw [writeBits_range, if_pos hw]
  have hslot : writeBits (List.range (3*I+5)) (vM3 I jx) (fun _ => false) CB = false := by
    rw [writeBits_range, if_neg (by omega)]
  rw [hval]
  by_cases hpA : p.1 = 3*I+2
  · -- THE CARRY WIRE — the release calculus, verbatim
    rw [hpA, vMIntNat_bit_carry]
    exact rd_rel_carry dim (3*I) (3*I+1) (3*I+2) CB _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _
      (pad_u_pureOf dim CB false _ hCBd hslot)
  · -- EVERY OTHER WIRE — the reading is carried through the whole tail
    rw [vMIntNat_bit_off I jx p.1 hpA]
    exact rd_rel dim (3*I) (3*I+1) (3*I+2) CB p.1 _ _
      (by omega) (by omega) (by omega) (by omega) hpA (by omega) _
      (pad_u_pureOf dim p.1 _ _ (by omega) (hG3 p.1 hlt))

/-- **THE TWO HALVES MEET**, parametrically — the row is about the circuit the FILE
    lowers to, not about a hand-built `Com`. -/
theorem gidneyMeasInteriorRev_meets_its_spec (F : Nat) (c : Ctx) (dim I CB : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim)
    (hCB : 3*I+5 ≤ CB) (hCBd : CB < dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I), ("cb", CB)]
            (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"]
              MapExpr.idM)).toBaseCom [] dim [("i", I), ("cb", CB)] 0 = some C) :
    specTriple maGidneyMeasInteriorRevReq maDefs (F+8) c dim C := by
  rw [mIntRev_lower] at hC
  cases hC
  simpa using gidneyMeasInteriorRev_correct F c dim I CB hIc hI1 hdim hCB hCBd

/-! ### §14i Anti-vacuity — the witness, and why `i = 1` is not degenerate

`i = 1` is the SMALLEST parameter the block admits (`requires 1 ≤ i`) and it already exercises a
REAL cell: the gadget's six wires are `3*(i-1)+2, 3*i, 3*i+1, 3*i+2, 3*(i+1), 3*(i+1)+1`, which at
`i = 1` are `2, 3, 4, 5, 6, 7` — PAIRWISE DISTINCT.  So all three prefix `CX`s move a bit between
two different wires, the `CZ` has distinct control and target, and the carry wire `5` is genuinely
written by `CX(2,5)` before it is measured.
At `i = 0` — which the `requires` forbids — `3*(i-1)+2` is MONUS and evaluates to `2`, aliasing
the carry wire with its own control and emitting a self-loop `CX(2,2)`
(`gidney-adder-n1-emits-cx-self-loop`).  That is the degeneracy this witness must avoid, and `1 ≤ i`
is exactly what rules it out.
`cb = 8` and `dim = 9` are likewise the SMALLEST admissible: `cb` must clear the `3*i+5 = 8`-wide
band (§14j) and `cb + 1 ≤ dim`. -/

/-- the six wires at `i = 1` really are six DIFFERENT wires — no aliasing, no self-loop. -/
theorem mIntRev_witness_wires_distinct :
    [3*(1-1)+2, 3*1, 3*1+1, 3*1+2, 3*(1+1), 3*(1+1)+1] = [2,3,4,5,6,7]
    ∧ ([2,3,4,5,6,7] : List Nat).Nodup := by
  refine ⟨rfl, by decide⟩

/-- …and the cell is not the identity on values: bit `5` is set on input and CLEARED on output,
    and the two `CX` targets `6`,`7` really receive it.  `32 = 2^5`, `192 = 2^6 + 2^7`. -/
theorem mIntRev_witness_cell_acts : vMIntNat 1 32 = 192 := by decide

/-- **THE ANTI-VACUITY WITNESS**, at `i = 1`, `cb = 8`, `dim = 9` — and the lowering is
    SUPPLIED by `mIntRev_lower` rather than assumed, so the row is a theorem about the circuit the
    file really parses to. -/
theorem gidneyMeasInteriorRev_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 9,
      (FormalRV.QParam.elabAt maGadgets [] 8 [("i", 1), ("cb", 8)]
          (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"]
            MapExpr.idM)).toBaseCom [] 9 [("i", 1), ("cb", 8)] 0 = some C
      ∧ specTriple maGidneyMeasInteriorRevReq maDefs (F+8)
          { vars := [("i", ((1 : Nat) : ℂ))] } 9 C := by
  refine ⟨_, mIntRev_lower 9 0 1 8, ?_⟩
  refine gidneyMeasInteriorRev_meets_its_spec F { vars := [("i", ((1 : Nat) : ℂ))] } 9 1 8
    (by simp [Ctx.lookupVar]) (by omega) (by omega) (by omega) (by omega) _
    (mIntRev_lower 9 0 1 8)


/-! ### §14j The `requires` of this block — and the defect it used to carry

`6605c469` added a record-band separation conjunct to the reverse-sweep blocks —
`gidneyMeasLastRev` (`3*i + 3 ≤ cb`), `gidneyMeasFirstRev` (`5 ≤ cb`), `measANDNRelease`
(`anc < s`).  **`gidneyMeasInteriorRev` was reported as having been missed**, on the strength of a
three-conjunct `requires` read out of a STALE `.olean` (`prog-edit-does-not-invalidate-the-olean`:
a `.prog` edit does not rebuild the module that parses it, so a row developed against an old image
reads an old `requires`).  That report is WRONG about the file as it stands, and the pin below is
how it stays refuted: the parse carries `3*i + 5 ≤ cb` as its FOURTH conjunct, and that conjunct is
EXACTLY the `hCB` hypothesis §14h assumes.

⇒ the row assumes nothing the block does not promise, so a `specSat`-level composition — which
DOES read `requires`, unlike `specTriple` — can discharge it.

THE PIN IS A `rfl` ON THE PARSE.  If the conjunct is ever dropped again this goes RED, which is
the only durable form the observation can take: at `cb = 3*(i+1)+1` the record write would land on
a wire the gadget's first `CX` has just written, the fixup would be selected by a DATA bit rather
than by the outcome, and both the `ensures` and the release would fail on the general input. -/

theorem mIntRev_requires_pinned : maGidneyMeasInteriorRevReq.requires
    = (SProp'.cmp CmpOp.le (SExpr.lit 1) (SExpr.var "i")).and
        ((SProp'.cmp CmpOp.le
            (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))
            (SExpr.var "dim")).and
          ((SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.var "cb") (SExpr.lit 1)) (SExpr.var "dim")).and
            (SProp'.cmp CmpOp.le
              (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "i")) (SExpr.lit 5))
              (SExpr.var "cb")))) := rfl

/-- …and the §14i witness point really is admitted by ALL FOUR conjuncts, read as arithmetic:
    `i = 1`, `cb = 8`, `dim = 9`.  Paired with `mIntRev_requires_pinned` — which says the parsed
    `requires` IS these four comparisons — this is what makes §14i a point of the block and not a
    point outside it (`unsatisfiable-hypothesis-passes-every-gate`).  `cb = 8` and `dim = 9` are
    the SMALLEST admissible: `cb` must clear the `3*i+5 = 8`-wide band and `cb + 1 ≤ dim`. -/
theorem mIntRev_witness_meets_the_requires :
    1 ≤ 1 ∧ 3*1+5 ≤ 9 ∧ 8+1 ≤ 9 ∧ 3*1+5 ≤ (8:Nat) := by decide

end FormalRV.Examples.MeasAdder
