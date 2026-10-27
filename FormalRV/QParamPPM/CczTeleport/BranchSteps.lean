import FormalRV.QParamPPM.CczTeleport.Kraus
import FormalRV.QParamPPM.T.GenericTProduction
import FormalRV.QParamSpecPPM.Capsules.ResourceCommutation

/-!
# Branch sums under measurements and classically controlled commands

A run of measurements and record-controlled commands on one input is a sum of branches
`G i (conjBy (K i) (T i))`: `T i` is the input with the branch's records written, `K i` the
branch's operator, `G i` the junk its fired gadgets left on their own wires (`LocalJ`).

* `LocalJ`: additive, and local for every operator that commutes on its wires; `LocalJ.comp`,
  `LocalJ.sum`, `LocalJ.supp`.
* `c_eval_sum`: `c_eval` is additive.
* `cond_step`: a record-controlled command fires on the branches whose record is set.
* `meas_step`: a recorded Pauli measurement splits every branch in two.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliBasisConjugation
open FormalRV.QParamPPM.GenericTChannel (projHalf_eq_halfProj)
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PauliProduct PFactor)

variable {dim : Nat}

/-! ## Junk on a set of wires -/

/-- A map that is additive and commutes with every operator that commutes on the wires `W`. -/
structure LocalJ (W : List Nat) (J : DensityMat dim → DensityMat dim) : Prop where
  add : JunkAdditive J
  loc : ∀ U : Square dim, (∀ w ∈ W, CommutesAt U w) → ResourceLocal U J

theorem LocalJ.id (W : List Nat) : LocalJ (dim := dim) W id :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem LocalJ.comp {W₁ W₂ : List Nat} {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LocalJ W₁ J₁) (h₂ : LocalJ W₂ J₂) : LocalJ (W₁ ++ W₂) (J₂ ∘ J₁) := by
  refine ⟨fun a b ↦ by simp only [Function.comp_apply]; rw [h₁.add, h₂.add], fun U hU σ ↦ ?_⟩
  have hU₁ : ∀ w ∈ W₁, CommutesAt U w := fun w hw ↦ hU w (List.mem_append_left _ hw)
  have hU₂ : ∀ w ∈ W₂, CommutesAt U w := fun w hw ↦ hU w (List.mem_append_right _ hw)
  simp only [Function.comp_apply]
  rw [h₂.loc U hU₂, h₁.loc U hU₁]

theorem LocalJ.mono {W W' : List Nat} {J : DensityMat dim → DensityMat dim} (h : LocalJ W J)
    (hW : ∀ w ∈ W, w ∈ W') : LocalJ W' J :=
  ⟨h.add, fun U hU ↦ h.loc U fun w hw ↦ hU w (hW w hw)⟩

theorem LocalJ.map_zero {W : List Nat} {J : DensityMat dim → DensityMat dim} (h : LocalJ W J) :
    J 0 = 0 := by
  have := h.add 0 0
  rw [add_zero] at this
  simpa using this

theorem LocalJ.sum {W : List Nat} {J : DensityMat dim → DensityMat dim} (h : LocalJ W J)
    {ι : Type*} (s : Finset ι) (f : ι → DensityMat dim) :
    J (∑ i ∈ s, f i) = ∑ i ∈ s, J (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

theorem LocalJ.conj {W : List Nat} {J : DensityMat dim → DensityMat dim} (h : LocalJ W J)
    {U : Square dim} (hU : ∀ w ∈ W, CommutesAt U w) (σ : DensityMat dim) :
    conjBy U (J σ) = J (conjBy U σ) :=
  h.loc U hU σ

/-- Junk keeps the support of every wire it does not touch. -/
theorem LocalJ.supp {W : List Nat} {J : DensityMat dim → DensityMat dim} (h : LocalJ W J)
    {w : Nat} (hw : w ∉ W) (b : Bool) {σ : DensityMat dim} (hσ : SuppAt dim w b σ) :
    SuppAt dim w b (J σ) := by
  have hc : ∀ v ∈ W, CommutesAt (BaseUCom.proj w dim b) v := fun v hv ↦
    pad_commutesAt (fun he ↦ hw (by rw [he]; exact hv)) _
  have := h.loc _ hc σ
  simp only [BaseUCom.proj_conjTranspose] at this
  show _ * J σ * _ = _
  rw [this, suppAt_keep hσ]

theorem localJ_qrJunk (A rr r0 r1 : Nat) :
    LocalJ (dim := dim) [A, rr, r0, r1] (qrJunk dim A rr r0 r1) := by
  refine ⟨FormalRV.QParamSpecPPM.ResourceCommutation.quarter_additive dim A rr r0 r1, fun U hU ↦ ?_⟩
  exact FormalRV.QParamPPM.GenericQuarterChannel.qrJunk_resourceLocal U (hU A (by simp)) (hU rr (by simp))
    (hU r0 (by simp)) (hU r1 (by simp))

/-! ## `c_eval` on sums -/

theorem c_eval_zero' (C : BaseCom dim) : c_eval C 0 = 0 := by
  have := c_eval_add C 0 0
  rw [add_zero] at this
  simpa using this

theorem c_eval_sum (C : BaseCom dim) {ι : Type*} (s : Finset ι) (f : ι → DensityMat dim) :
    c_eval C (∑ i ∈ s, f i) = ∑ i ∈ s, c_eval C (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, c_eval_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, c_eval_add, ih]

/-! ## A record-controlled command -/

/-- ★ **A record-controlled command on a branch sum**: it runs on exactly the branches whose
record is set, and leaves the others. -/
theorem cond_step {ι : Type*} [Fintype ι] (r : Nat) (Q : BaseCom dim) (S S' : ι → DensityMat dim)
    (sel : ι → Bool) (hsupp : ∀ i, SuppAt dim r (sel i) (S i))
    (htrue : ∀ i, sel i = true → c_eval Q (S i) = S' i)
    (hfalse : ∀ i, sel i = false → S' i = S i) :
    c_eval (Com.meas r Q Com.cskip) (∑ i, S i) = ∑ i, S' i := by
  rw [c_eval_meas, c_eval_skip_rw]
  simp only [BaseUCom.proj_conjTranspose, Finset.mul_sum, Finset.sum_mul, c_eval_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h : sel i
  · have hk := suppAt_kill (hsupp i)
    rw [h] at hk
    simp only [Bool.not_false] at hk
    rw [hk, c_eval_zero', zero_add, hfalse i h]
    have := hsupp i
    rw [h] at this
    exact suppAt_keep this
  · have hk := suppAt_kill (hsupp i)
    rw [h] at hk
    simp only [Bool.not_true] at hk
    have hs := hsupp i
    rw [h] at hs
    rw [hk, add_zero, suppAt_keep hs, htrue i h]

/-! ## A recorded Pauli measurement -/

/-- The input with the record `r` written as `b`. -/
noncomputable def flip (r : Nat) (b : Bool) (σ : DensityMat dim) : DensityMat dim :=
  if b then conjBy (pad_u dim r σx) σ else σ

theorem flip_comm {r : Nat} {K : Square dim} (hK : CommutesAt K r) (b : Bool) (σ : DensityMat dim) :
    conjBy K (flip r b σ) = flip r b (conjBy K σ) := by
  cases b
  · rfl
  · simp only [flip, if_true, ← conjBy_mul, hK σx]

/-- ★ **A recorded Pauli measurement on a branch sum**: each branch splits by the outcome, which
is written to the record; the projector joins the branch's operator. -/
theorem meas_step {ι : Type*} [Fintype ι] (M r : Nat) (P : PauliProduct) (hM : M < dim)
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim)
    (hMP : M ∉ P.map PFactor.qubit) (hrP : r ∉ P.map PFactor.qubit) (hrM : r ≠ M)
    (K : ι → Square dim) (T : ι → DensityMat dim)
    (hTM : ∀ i, SuppAt dim M false (T i))
    (hKM : ∀ i, K i * BaseUCom.proj M dim false = BaseUCom.proj M dim false * K i)
    (hKr : ∀ i, CommutesAt (K i) r) (hPr : CommutesAt (paulis dim P) r) :
    c_eval (measurementCom dim M r P) (∑ i, conjBy (K i) (T i)) =
      ∑ p : ι × Bool, conjBy (projHalf (paulis dim P) p.2 * K p.1) (flip r p.2 (T p.1)) := by
  rw [c_eval_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : SuppAt dim M false (conjBy (K i) (T i)) := suppAt_conjBy _ (hKM i) (hTM i)
  rw [measurement_channel_clean dim M r P hM hd hw hMP hrP hrM _ hS, Fintype.sum_bool]
  have hPK : ∀ b, CommutesAt (halfProj dim (QParamPPM.LadderConjugation.signOf b) (paulis dim P) *
      K i) r := fun b ↦ CommutesAt.mul (hPr.halfProj _) (hKr i)
  simp only [flip, if_true, Bool.false_eq_true, if_false, projHalf_eq_halfProj]
  congr 1
  calc conjBy (pad_u dim r σx) (conjBy (halfProj dim (QParamPPM.LadderConjugation.signOf true)
          (paulis dim P)) (conjBy (K i) (T i)))
      = conjBy (pad_u dim r σx * (halfProj dim (QParamPPM.LadderConjugation.signOf true)
          (paulis dim P) * K i)) (T i) := by rw [conjBy_mul, conjBy_mul]
    _ = conjBy ((halfProj dim (QParamPPM.LadderConjugation.signOf true) (paulis dim P) * K i) *
          pad_u dim r σx) (T i) := by rw [hPK true σx]
    _ = _ := by rw [conjBy_mul, conjBy_mul]
  rw [conjBy_mul]

end FormalRV.QParamPPM.CczTeleport
