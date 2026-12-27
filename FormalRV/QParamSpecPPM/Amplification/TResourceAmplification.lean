import FormalRV.QParamSpecPPM.Amplification.ResourceAmplification
import FormalRV.QParamSpecPPM.Capsules.TFrameClosure

/-!
# Continuity of the conditional quarter resource map in T injection

This module proves continuity of the actual conditional quarter resource map in T injection. Both branch
contributions are bounded, including the branch that skips injection (`branch_sum_lipschitz`,
`conditionalFactor`, `conditional_lipschitz`); `positiveFactor` and `negativeFactor` with
`positive_lipschitz` and `negative_lipschitz` cover the two T signs. No additivity, frame equation or
channel contraction is a caller assumption.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.TResourceAmplification

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ExactChannelBounds
open FormalRV.QParamSpecPPM.ResourceAmplification
open FormalRV.QParamSpecPPM.ConditionalCapsule FormalRV.QParamSpecPPM.TFrameClosure
open FormalRV.QParamPPM.GenericTProduction (positiveJ)
open FormalRV.QParamPPM.QuarterRotEncapsulation
open Matrix
open scoped Matrix.Norms.L2Operator

theorem conjugation_lipschitz {dim : Nat} (U : Square dim) (σ τ : DensityMat dim) :
    ‖conjBy U σ - conjBy U τ‖ ≤ conjugationFactor U * ‖σ - τ‖ := by
  have hs : conjBy U σ - conjBy U τ = conjBy U (σ - τ) := by
    simp only [conjBy, Matrix.mul_sub, Matrix.sub_mul]
  rw [hs]
  exact conjugation_bound_rw (dim := dim) U (σ - τ)

theorem branch_sum_lipschitz {dim : Nat} (U V : Square dim)
    (J : DensityMat dim → DensityMat dim) (B : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖) (σ τ : DensityMat dim) :
    ‖(J (conjBy U σ) + conjBy V σ) - (J (conjBy U τ) + conjBy V τ)‖ ≤
      (B * conjugationFactor U + conjugationFactor V) * ‖σ - τ‖ := by
  have hu := conjugation_lipschitz U σ τ
  have hv := conjugation_lipschitz V σ τ
  have hj : ‖J (conjBy U σ) - J (conjBy U τ)‖ ≤
      B * (conjugationFactor U * ‖σ - τ‖) :=
    (hJ _ _).trans (mul_le_mul_of_nonneg_left hu hB)
  have he : (J (conjBy U σ) + conjBy V σ) - (J (conjBy U τ) + conjBy V τ) =
      (J (conjBy U σ) - J (conjBy U τ)) + (conjBy V σ - conjBy V τ) := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hj hv).trans_eq (by ring))

noncomputable def conditionalFactor (dim r : Nat) (B : ℝ) : ℝ :=
  B * conjugationFactor (BaseUCom.proj r dim true) +
    conjugationFactor (BaseUCom.proj r dim false)

theorem conditionalFactor_nonneg (dim r : Nat) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ conditionalFactor dim r B := by
  unfold conditionalFactor conjugationFactor
  positivity

theorem conditional_lipschitz {dim : Nat} (r : Nat)
    (J : DensityMat dim → DensityMat dim) (B : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖) (σ τ : DensityMat dim) :
    ‖conditionalJ r J σ - conditionalJ r J τ‖ ≤
      conditionalFactor dim r B * ‖σ - τ‖ := by
  simpa only [conditionalJ, conditionalFactor, conjBy, BaseUCom.proj_conjTranspose] using!
    branch_sum_lipschitz (BaseUCom.proj r dim true) (BaseUCom.proj r dim false) J B hB hJ σ τ

noncomputable def positiveFactor (dim A ar a0 a1 B br b0 b1 : Nat) : ℝ :=
  conditionalFactor dim a0 (quarterFactor dim B br b0 b1) * quarterFactor dim A ar a0 a1

noncomputable def negativeFactor (dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat) : ℝ :=
  quarterFactor dim C cr c0 c1 * positiveFactor dim A ar a0 a1 B br b0 b1

theorem positiveFactor_nonneg (dim A ar a0 a1 B br b0 b1 : Nat) :
    0 ≤ positiveFactor dim A ar a0 a1 B br b0 b1 :=
  mul_nonneg (conditionalFactor_nonneg _ _ _ (quarterFactor_nonneg _ _ _ _ _))
    (quarterFactor_nonneg _ _ _ _ _)

theorem negativeFactor_nonneg (dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat) :
    0 ≤ negativeFactor dim A ar a0 a1 B br b0 b1 C cr c0 c1 :=
  mul_nonneg (quarterFactor_nonneg _ _ _ _ _) (positiveFactor_nonneg _ _ _ _ _ _ _ _ _)

theorem positive_lipschitz (dim A ar a0 a1 B br b0 b1 : Nat) (σ τ : DensityMat dim) :
    ‖positiveJ dim A ar a0 a1 B br b0 b1 σ - positiveJ dim A ar a0 a1 B br b0 b1 τ‖ ≤
      positiveFactor dim A ar a0 a1 B br b0 b1 * ‖σ - τ‖ := by
  unfold positiveJ positiveFactor
  exact comp (conditionalFactor_nonneg _ _ _ (quarterFactor_nonneg _ _ _ _ _))
    (quarter_lipschitz dim A ar a0 a1)
    (conditional_lipschitz a0 (qrJunk dim B br b0 b1) _
      (quarterFactor_nonneg _ _ _ _ _) (quarter_lipschitz dim B br b0 b1)) σ τ

theorem negative_lipschitz (dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat)
    (σ τ : DensityMat dim) :
    ‖negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 σ -
        negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1 τ‖ ≤
      negativeFactor dim A ar a0 a1 B br b0 b1 C cr c0 c1 * ‖σ - τ‖ := by
  unfold negativeJ negativeFactor
  exact comp (quarterFactor_nonneg _ _ _ _ _)
    (positive_lipschitz dim A ar a0 a1 B br b0 b1)
    (quarter_lipschitz dim C cr c0 c1) σ τ

#verify_clean conditional_lipschitz
#verify_clean positive_lipschitz
#verify_clean negative_lipschitz

end FormalRV.QParamSpecPPM.TResourceAmplification
