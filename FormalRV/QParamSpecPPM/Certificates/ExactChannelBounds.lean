import FormalRV.QParamSpecPPM.Certificates.StructuralCertificate

/-!
# Compositional operator-norm factors for `BaseCom`

This module computes conservative operator-norm factors compositionally from `BaseCom`:
`conjugationFactor` and `factor`, with `channel_bound` and `channel_lipschitz`. These discharge
amplification side conditions for exact local certificates without assuming a bound on the composite
command being certified.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ExactChannelBounds

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.StructuralCertificate
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def conjugationFactor {dim : Nat} (U : Square dim) : ℝ := ‖U‖ * ‖Uᴴ‖

theorem conjugation_bound {dim : Nat} (U ρ : Square dim) :
    ‖U * ρ * Uᴴ‖ ≤ conjugationFactor U * ‖ρ‖ := by
  calc
    ‖U * ρ * Uᴴ‖ ≤ ‖U * ρ‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖ρ‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by unfold conjugationFactor; ring

noncomputable def factor {dim : Nat} : BaseCom dim → ℝ
  | .cskip => 1
  | .embedU u => conjugationFactor (uc_eval u)
  | .useq a b => factor b * factor a
  | .meas r a b => factor a * conjugationFactor (BaseUCom.proj r dim true) +
      factor b * conjugationFactor (BaseUCom.proj r dim false)

theorem factor_nonneg {dim : Nat} (C : BaseCom dim) : 0 ≤ factor C := by
  induction C with
  | cskip => exact zero_le_one
  | embedU u => exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  | useq a b ha hb => exact mul_nonneg hb ha
  | meas r a b ha hb =>
      exact add_nonneg (mul_nonneg ha (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_nonneg hb (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem channel_bound {dim : Nat} (C : BaseCom dim) (ρ : DensityMat dim) :
    ‖c_eval C ρ‖ ≤ factor C * ‖ρ‖ := by
  induction C generalizing ρ with
  | cskip => simp [factor]
  | embedU u => exact conjugation_bound _ _
  | useq a b ha hb =>
      exact (hb _).trans (by simpa [factor, mul_assoc] using!
        mul_le_mul_of_nonneg_left (ha ρ) (factor_nonneg b))
  | meas r a b ha hb =>
      rw [c_eval_meas]
      apply (norm_add_le _ _).trans
      calc
        _ ≤ factor a * ‖BaseUCom.proj r dim true * ρ * (BaseUCom.proj r dim true)ᴴ‖ +
            factor b * ‖BaseUCom.proj r dim false * ρ * (BaseUCom.proj r dim false)ᴴ‖ :=
          add_le_add (ha _) (hb _)
        _ ≤ factor a * (conjugationFactor (BaseUCom.proj r dim true) * ‖ρ‖) +
            factor b * (conjugationFactor (BaseUCom.proj r dim false) * ‖ρ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (conjugation_bound _ _) (factor_nonneg a))
            (mul_le_mul_of_nonneg_left (conjugation_bound _ _) (factor_nonneg b))
        _ = _ := by simp only [factor]; ring

theorem channel_lipschitz {dim : Nat} (C : BaseCom dim) (ρ σ : DensityMat dim) :
    ‖c_eval C ρ - c_eval C σ‖ ≤ factor C * ‖ρ - σ‖ := by
  rw [← c_eval_sub]
  exact channel_bound _ _

theorem seq_id {dim : Nat} (A B : BaseCom dim) :
    SeqConditions [] [] [] A B id id 0 (factor A) (factor B) := by
  refine ⟨junkCommutesWith_id _, ?_, ?_, le_refl 0, factor_nonneg B, ?_, ?_⟩
  · intro ρ _; exact cleanOn_nil ρ
  · intro ρ _; exact cleanOn_nil _
  · intro ρ _; exact channel_bound A ρ
  · exact channel_lipschitz B

theorem cif_id (dim r : Nat) :
    CifConditions r [] [] (id : DensityMat dim → DensityMat dim) 0
      (conjugationFactor (BaseUCom.proj r dim true)) := by
  refine ⟨le_refl 0, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro ρ _; exact cleanOn_nil _
  · intro ρ _; exact conjugation_bound _ _

#verify_clean FormalRV.QParamSpecPPM.ExactChannelBounds.channel_bound
#verify_clean FormalRV.QParamSpecPPM.ExactChannelBounds.channel_lipschitz

end FormalRV.QParamSpecPPM.ExactChannelBounds
