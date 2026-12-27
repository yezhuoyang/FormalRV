import FormalRV.QParamSpecPPM.Capsules.ClassicalRead
import FormalRV.QParamSpecPPM.Amplification.ResourceAmplificationBounds

/-!
# Approximate retained-control lowering

This module proves approximate retained-control lowering: `approximate_on` charges only the taken child's
compilation error, and the skipped branch is exactly the identity. The child need not be exact.
`projected_norm` and `conditional_lipschitz` are the supporting bounds.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ConditionalApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamSpecPPM.ExactChannelBounds
open FormalRV.QParamPPM.MeasureResetCore
open scoped Matrix.Norms.L2Operator

theorem projected_norm (dim r : Nat) (b : Bool) (ρ : DensityMat dim) :
    ‖BaseUCom.proj r dim b * ρ * BaseUCom.proj r dim b‖ ≤ ‖ρ‖ := by
  have h := conjugation_bound (BaseUCom.proj r dim b) ρ
  rw [BaseUCom.proj_conjTranspose] at h
  exact h.trans (by simpa only [one_mul] using! (mul_le_mul_of_nonneg_right
    (ResourceAmplificationBounds.projectorFactor_le_one dim r b) (norm_nonneg ρ)))

theorem approximate_on {dim r : Nat} {W Wb : List Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε : ℝ}
    (h : ApproxLowersUpToJunkOn Wb Cp Cs J ε) (hε : 0 ≤ ε)
    (hclean : ∀ ρ, CleanOn dim W ρ → CleanOn dim Wb
      (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true))
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) (c_eval Cs)) :
    ApproxLowersUpToJunkOn W (Com.meas r Cp Com.cskip) (Com.meas r Cs Com.cskip)
      (conditionalJ r J) ε := by
  intro ρ hρ
  have ht := support_of_local hlocal (suppAt_of_proj dim r true ρ)
  have hf := suppAt_of_proj dim r false ρ
  simp only [c_eval, BaseUCom.proj_conjTranspose]
  rw [reassemble J ht hf, add_sub_add_right_eq_sub]
  exact (h _ (hclean ρ hρ)).trans
    (mul_le_mul_of_nonneg_left (projected_norm dim r true ρ) hε)

theorem conditional_lipschitz {dim r : Nat} {J : DensityMat dim → DensityMat dim}
    {B : ℝ} (hB : 0 ≤ B) (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖)
    (σ τ : DensityMat dim) :
    ‖conditionalJ r J σ - conditionalJ r J τ‖ ≤ (B + 1) * ‖σ - τ‖ :=
  (TResourceAmplification.conditional_lipschitz r J B hB hJ σ τ).trans
    (mul_le_mul_of_nonneg_right (ResourceAmplificationBounds.conditionalFactor_le dim r B hB)
      (norm_nonneg _))

#verify_clean projected_norm
#verify_clean approximate_on
#verify_clean conditional_lipschitz

end FormalRV.QParamSpecPPM.ConditionalApproximation
