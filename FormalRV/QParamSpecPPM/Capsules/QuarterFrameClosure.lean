import FormalRV.QParamPPM.JunkForget
import FormalRV.QParamPPM.Quarter.GenericQuarterPhysical
import FormalRV.QParamSpecPPM.CompilationClauses.CheckedCompilation

/-!
# Strong data-frame closure for generic quarter rotations

The reset is absorbed by forgetting its resource wires. Unlike the older clean-ancilla lemma,
the rotation ancilla may start dirty or entangled with the data; only its reset record must be
clean. This matches the generic physical capsule's precondition and the checked compilation
row's full retained-data requirement.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.QuarterFrameClosure

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.JunkForget FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.CheckedCompilation
open Matrix

theorem resetAt_dephase (dim A : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim A)
      (conjBy (BaseUCom.proj A dim true) ρ + conjBy (BaseUCom.proj A dim false) ρ) =
      c_eval (resetAt dim A) ρ := by
  have htf := FormalRV.QParamPPM.MeasureResetCore.proj_mul_proj_ne dim A true
  have hft := FormalRV.QParamPPM.MeasureResetCore.proj_mul_proj_ne dim A false
  have hz : conjBy (0 : Square dim) ρ = 0 := by simp [conjBy]
  simp only [Bool.not_true, Bool.not_false] at htf hft
  unfold resetAt
  rw [c_eval_meas_X_conj, c_eval_meas_X_conj]
  simp only [conjBy_add, ← conjBy_mul, proj_mul_proj_self, htf, hft,
    hz, Matrix.mul_zero, zero_add, add_zero]

/-- Dephasing a wire which is subsequently erased does not change the retained data. -/
theorem forgetRest_dephase (dim A : Nat) :
    ∀ (rs : List Nat), A ∈ rs → ∀ ρ : DensityMat dim,
      forgetRest dim rs
        (conjBy (BaseUCom.proj A dim true) ρ + conjBy (BaseUCom.proj A dim false) ρ) =
          forgetRest dim rs ρ
  | [], h, _ => absurd h (by simp)
  | w :: rs, h, ρ => by
    by_cases hw : w = A
    · subst w
      rw [forgetRest_cons, forgetRest_cons, resetAt_dephase]
    · have hmem : A ∈ rs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hw
        · exact h
      rw [forgetRest_cons, forgetRest_cons, c_eval_add,
        proj_true_eq_pad, proj_false_eq_pad,
        resetAt_comm_conjBy_pad dim w A hw proj1,
        resetAt_comm_conjBy_pad dim w A hw proj0]
      exact forgetRest_dephase dim A rs hmem _

theorem forgetRest_recorded_measure (dim A r : Nat) (rs : List Nat)
    (hA : A ∈ rs) (hr : r ∈ rs) (ρ : DensityMat dim) :
    forgetRest dim rs
      (c_eval (Com.meas A (Com.embedU (BaseUCom.X r)) Com.cskip) ρ) =
        forgetRest dim rs ρ := by
  rw [c_eval_meas_X_conj, forgetRest_add, forgetRest_conjBy_padX_mem dim r rs hr,
    ← forgetRest_add, forgetRest_dephase dim A rs hA]

/-- Both the measured ancilla and the reset record are erased, including their correlations. -/
theorem forgetRest_reset_recorded (dim A rr : Nat) (rs : List Nat)
    (hA : A ∈ rs) (hr : rr ∈ rs) (ρ : DensityMat dim) :
    forgetRest dim rs (c_eval (mzIntoComC dim A rr) ρ) = forgetRest dim rs ρ := by
  rw [mzIntoComC, c_eval_useq_rw, forgetRest_recorded_measure dim rr A rs hr hA,
    forgetRest_recorded_measure dim A rr rs hA hr]

theorem forgetRest_prepared_X (dim A r1 : Nat) (hA : A < dim) (hr1A : r1 ≠ A)
    (rs : List Nat) (hArs : A ∈ rs) (hr1 : r1 ∈ rs)
    (τ : DensityMat dim) (hτA : SuppAt dim A false τ) :
    forgetRest dim rs (c_eval (measXrecComC dim A r1) (c_eval (prepYComC dim A) τ)) =
      forgetRest dim rs τ := by
  have hK : ∀ b, conjBy (projX dim A b) (conjBy (pad_u dim A prepY) τ) =
      conjBy (pad_u dim A (qrKraus b)) τ := by
    intro b
    rw [projX_eq_pad dim A hA, ← conjBy_mul, pad_u_mul_pad_u]
    rfl
  rw [prepY_channel dim A τ hτA, measXrec_channel dim A r1 hA hr1A, hK, hK,
    forgetRest_add, forgetRest_conjBy_padX_mem dim r1 rs hr1,
    forgetRest_conjBy_pad_clean dim A (qrKraus true) rs hArs τ hτA,
    forgetRest_conjBy_pad_clean dim A (qrKraus false) rs hArs τ hτA,
    ← add_smul, junkWeight_sum, one_smul]

/-- Strong quarter-junk erasure: the ancilla may start dirty; its reset record is clean. -/
theorem forgetRest_qrJunk_dirty_ancilla (dim A rr r0 r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hAr : A ≠ rr) (hr1A : r1 ≠ A)
    (rs : List Nat) (hArs : A ∈ rs) (hrrs : rr ∈ rs)
    (hr0 : r0 ∈ rs) (hr1 : r1 ∈ rs)
    (ρ : DensityMat dim) (hρr : SuppAt dim rr false ρ) :
    forgetRest dim rs (qrJunk dim A rr r0 r1 ρ) = forgetRest dim rs ρ := by
  have hm : ∀ σ, forgetRest dim rs (mixOn dim r0 σ) = forgetRest dim rs σ := by
    intro σ
    rw [mixOn_conjBy, forgetRest_smul, forgetRest_add,
      forgetRest_conjBy_padX_mem dim r0 rs hr0, ← two_smul ℂ, smul_smul]
    norm_num
  have hclean := mzInto_lands_clean dim A rr hA hrr hAr ρ hρr
  change forgetRest dim rs (mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) ρ)) = _
  rw [hm, qrJunkCom, c_eval_useq_rw, c_eval_useq_rw,
    forgetRest_prepared_X dim A r1 hA hr1A rs hArs hr1 _ hclean,
    forgetRest_reset_recorded dim A rr rs hArs hrrs]

/-- The exact strong frame obligation used in `CheckedCompilation.meaning.localFrame`. -/
theorem quarter_frameClosed (dim A rr r0 r1 : Nat)
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hr1A : r1 ≠ A) (data clean : List Nat)
    (hdata : ∀ w ∈ [A, rr, r0, r1], w ∉ data) (hclean : rr ∈ clean) :
    FrameClosedOn dim data clean (qrJunk dim A rr r0 r1) := by
  intro ρ hρ
  apply forgetRest_qrJunk_dirty_ancilla dim A rr r0 r1 hA hrr hAr hr1A
  · simp [restWires, hA, hdata A (by simp)]
  · simp [restWires, hrr, hdata rr (by simp)]
  · simp [restWires, hr0, hdata r0 (by simp)]
  · simp [restWires, hr1, hdata r1 (by simp)]
  · exact hρ rr hclean

/-- Local frame closure composes when earlier junk preserves the next fresh-resource contract. -/
theorem frameClosed_comp {dim : Nat} {data clean first second : List Nat}
    {J1 J2 : DensityMat dim → DensityMat dim}
    (h1 : FrameClosedOn dim data first J1) (h2 : FrameClosedOn dim data second J2)
    (hfirst : ∀ ρ, CleanOn dim clean ρ → CleanOn dim first ρ)
    (hsecond : ∀ ρ, CleanOn dim clean ρ → CleanOn dim second (J1 ρ)) :
    FrameClosedOn dim data clean (J2 ∘ J1) := by
  intro ρ hρ
  exact (h2 (J1 ρ) (hsecond ρ hρ)).trans (h1 ρ (hfirst ρ hρ))

end FormalRV.QParamSpecPPM.QuarterFrameClosure

#verify_clean FormalRV.QParamSpecPPM.QuarterFrameClosure.forgetRest_qrJunk_dirty_ancilla
#verify_clean FormalRV.QParamSpecPPM.QuarterFrameClosure.quarter_frameClosed
#verify_clean FormalRV.QParamSpecPPM.QuarterFrameClosure.frameClosed_comp
