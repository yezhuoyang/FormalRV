import FormalRV.QParamSpecPPM.Certificates.ExactChannelBounds
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation

/-!
# Global continuity of concrete resource maps

This module proves global continuity of concrete resource maps, using the actual matrix norm and the
`BaseCom` bound interpreter, including reset and measurement. `comp` composes Lipschitz bounds,
`mixFactor` with `mix_lipschitz` covers the mixing step, and `quarterFactor` with `quarter_lipschitz` the
quarter resource map. They make no contraction assumption about a quantum channel in operator norm.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ResourceAmplification

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ExactChannelBounds
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.MeasureResetCore
open Matrix
open scoped Matrix.Norms.L2Operator

theorem comp {dim : Nat} {J1 J2 : DensityMat dim → DensityMat dim} {B1 B2 : ℝ}
    (h2 : 0 ≤ B2)
    (hJ1 : ∀ σ τ, ‖J1 σ - J1 τ‖ ≤ B1 * ‖σ - τ‖)
    (hJ2 : ∀ σ τ, ‖J2 σ - J2 τ‖ ≤ B2 * ‖σ - τ‖) :
    ∀ σ τ, ‖(J2 ∘ J1) σ - (J2 ∘ J1) τ‖ ≤ (B2 * B1) * ‖σ - τ‖ := by
  intro σ τ
  exact (hJ2 _ _).trans (by simpa only [mul_assoc] using!
    mul_le_mul_of_nonneg_left (hJ1 σ τ) h2)

noncomputable def mixFactor (dim r : Nat) : ℝ :=
  ‖(1 / 2 : ℂ)‖ * (1 + conjugationFactor (pad_u dim r σx))

theorem mixFactor_nonneg (dim r : Nat) : 0 ≤ mixFactor dim r := by
  unfold mixFactor conjugationFactor
  positivity

theorem conjugation_bound_rw {dim : Nat} (U ρ : Square dim) :
    ‖conjBy U ρ‖ ≤ conjugationFactor U * ‖ρ‖ :=
  conjugation_bound (dim := dim) U ρ

/-- Prove the norm algebra before instantiating the padded operator. This keeps
kernel conversion from unfolding an operator-norm implementation at every step. -/
theorem twirl_bound {dim : Nat} (U ρ : Square dim) :
    ‖(1 / 2 : ℂ) • (ρ + conjBy U ρ)‖ ≤
      (‖(1 / 2 : ℂ)‖ * (1 + conjugationFactor U)) * ‖ρ‖ := by
  have hc : ‖conjBy U ρ‖ ≤ conjugationFactor U * ‖ρ‖ :=
    conjugation_bound_rw (dim := dim) U ρ
  have hadd : ‖ρ‖ + ‖conjBy U ρ‖ ≤ ‖ρ‖ + conjugationFactor U * ‖ρ‖ :=
    add_le_add (le_refl ‖ρ‖) hc
  rw [norm_smul]
  calc
    _ ≤ ‖(1 / 2 : ℂ)‖ * (‖ρ‖ + ‖conjBy U ρ‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖(1 / 2 : ℂ)‖ * (‖ρ‖ + conjugationFactor U * ‖ρ‖) :=
      mul_le_mul_of_nonneg_left hadd (norm_nonneg (1 / 2 : ℂ))
    _ = (‖(1 / 2 : ℂ)‖ * (1 + conjugationFactor U)) * ‖ρ‖ := by ring

theorem mix_bound (dim r : Nat) (ρ : DensityMat dim) :
    ‖mixOn dim r ρ‖ ≤ mixFactor dim r * ‖ρ‖ := by
  rw [mixOn_conjBy]
  exact twirl_bound (dim := dim) (pad_u dim r σx) ρ

theorem mix_sub (dim r : Nat) (σ τ : DensityMat dim) :
    mixOn dim r (σ - τ) = mixOn dim r σ - mixOn dim r τ := by
  simp only [mixOn, Matrix.mul_sub, Matrix.sub_mul, smul_sub, smul_add]
  abel

theorem mix_lipschitz (dim r : Nat) (σ τ : DensityMat dim) :
    ‖mixOn dim r σ - mixOn dim r τ‖ ≤ mixFactor dim r * ‖σ - τ‖ := by
  rw [← mix_sub]
  exact mix_bound dim r (σ - τ)

noncomputable def quarterFactor (dim A rr r0 r1 : Nat) : ℝ :=
  mixFactor dim r0 * factor (qrJunkCom dim A rr r1)

theorem quarterFactor_nonneg (dim A rr r0 r1 : Nat) : 0 ≤ quarterFactor dim A rr r0 r1 :=
  mul_nonneg (mixFactor_nonneg dim r0) (factor_nonneg _)

/-- The complete actual quarter-junk map, not an assumed replacement channel. -/
theorem quarter_lipschitz (dim A rr r0 r1 : Nat) (σ τ : DensityMat dim) :
    ‖qrJunk dim A rr r0 r1 σ - qrJunk dim A rr r0 r1 τ‖ ≤
      quarterFactor dim A rr r0 r1 * ‖σ - τ‖ := by
  unfold qrJunk quarterFactor
  exact comp (mixFactor_nonneg dim r0) (channel_lipschitz (qrJunkCom dim A rr r1))
    (mix_lipschitz dim r0) σ τ

#verify_clean comp
#verify_clean mix_lipschitz
#verify_clean quarter_lipschitz

end FormalRV.QParamSpecPPM.ResourceAmplification
