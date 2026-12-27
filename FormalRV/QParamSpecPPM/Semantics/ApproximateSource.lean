import FormalRV.QParamSpecPPM.Semantics.ApproximateSpec
import FormalRV.QParamSpecPPM.Semantics.Approximation

/-!
# Composing source approximation with local compilation error

An already approximate source postcondition is reused without pretending it is exact. The
resource map's explicit Lipschitz constant scales the source error; compilation adds its own
error. The resulting bound is checked against the target's parsed `within` expression.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateSource

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec
open scoped Matrix.Norms.L2Operator

/-- Compose the two errors at one parsed input, retaining the source's exact comparison state. -/
theorem assertion_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source target : Assertion) (hin : source.ket = target.ket)
    (ρin ρs ρp : DensityMat dim) (J : DensityMat dim → DensityMat dim) (ε L : ℝ)
    (hs : approxAssertionHolds de fuel c dim source ρin ρs)
    (hw : errorWellFormed de fuel c target)
    (hc : ‖ρp - J ρs‖ ≤ ε * ‖ρin‖)
    (hL : 0 ≤ L)
    (hlip : ∀ σ τ, ‖J σ - J τ‖ ≤ L * ‖σ - τ‖)
    (hpost : ∀ σ, assertionHolds de fuel c dim source σ →
      assertionHolds de fuel c dim source (J σ))
    (hb : ε + L * errorValue de fuel c source ≤ errorValue de fuel c target) :
    approxAssertionHolds de fuel c dim target ρin ρp := by
  obtain ⟨_, σ, hσ, he⟩ := hs
  refine ⟨hw, J σ, (assertionHolds_congr_ket de fuel c dim hin _).mp (hpost σ hσ), ?_⟩
  calc
    ‖ρp - J σ‖ ≤ ‖ρp - J ρs‖ + ‖J ρs - J σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε * ‖ρin‖ + L * ‖ρs - σ‖ := add_le_add hc (hlip ρs σ)
    _ ≤ ε * ‖ρin‖ + L * (errorValue de fuel c source * ‖ρin‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left he hL)
    _ = (ε + L * errorValue de fuel c source) * ‖ρin‖ := by ring
    _ ≤ errorValue de fuel c target * ‖ρin‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Without resource junk, approximation errors add with no extra amplification hypothesis. -/
theorem assertion_of_source_id (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source target : Assertion) (hin : source.ket = target.ket)
    (ρin ρs ρp : DensityMat dim) (ε : ℝ)
    (hs : approxAssertionHolds de fuel c dim source ρin ρs)
    (hw : errorWellFormed de fuel c target) (hc : ‖ρp - ρs‖ ≤ ε * ‖ρin‖)
    (hb : ε + errorValue de fuel c source ≤ errorValue de fuel c target) :
    approxAssertionHolds de fuel c dim target ρin ρp := by
  apply assertion_of_source de fuel c dim source target hin ρin ρs ρp id ε 1 hs hw hc
    (by norm_num) (by intros; simp only [id_eq, one_mul, le_refl]) (fun _ h ↦ h)
  simpa only [one_mul] using! hb

#verify_clean FormalRV.QParamSpecPPM.ApproximateSource.assertion_of_source
#verify_clean FormalRV.QParamSpecPPM.ApproximateSource.assertion_of_source_id

end FormalRV.QParamSpecPPM.ApproximateSource
