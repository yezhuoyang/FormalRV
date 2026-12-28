import FormalRV.QParamSpecPPM.Amplification.ResourceContraction
import FormalRV.QParamSpecPPM.Regions.ApproximateHRegion

/-!
# Unit amplification for the allocating H cell

This module gives unit amplification for the actual allocating H cell, obtained from its exact
encapsulation and the proved contraction of its resource map: `of_exact`, `leaf_bound`, `junk_bound`,
`junk_lipschitz` and `single`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContractiveHRegion

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ResourceContraction
open scoped Matrix.Norms.L2Operator

theorem of_exact {dim D M lo hi : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim}
    (h : RegionComposition.Capsule dim D M lo hi Cp Cs J)
    (hS : ∀ ρ, ‖c_eval Cs ρ‖ ≤ ‖ρ‖) (hJ : ∀ ρ, ‖J ρ‖ ≤ ‖ρ‖)
    (hL : ∀ σ τ, ‖J σ - J τ‖ ≤ ‖σ - τ‖) :
    ApproximateRegionComposition.Capsule dim D M lo hi Cp Cs J 0 1 1 1 := by
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before
    syndrome_lt := h.syndrome_lt, lowering := approxLowersUpToJunkOn_of_exact h.lowering
    source_fresh := h.source_fresh, commutes := h.commutes
    preserves_future := h.preserves_future, command_preserves := h.command_preserves
    frame := h.frame, resource_local := h.resource_local
    error_nonneg := le_refl 0, target_amp_nonneg := zero_le_one
    ideal_amp_nonneg := zero_le_one, junk_amp_nonneg := zero_le_one
    target_bound := ?_, ideal_lipschitz := ?_, junk_lipschitz := ?_ }
  · intro ρ hρ
    rw [h.lowering ρ hρ, one_mul]
    exact (hJ _).trans (hS ρ)
  · intro σ τ
    rw [one_mul]
    apply (hL _ _).trans
    rw [← c_eval_sub]
    exact hS (σ - τ)
  · simpa only [one_mul] using! hL

theorem leaf_bound (dim AB MB k : Nat) (hk : k < 3)
    (ha : AB + 3 ≤ MB) (hr : MB + 9 ≤ dim) (ρ : DensityMat dim) :
    ‖HRegion.leafJunk dim AB MB k ρ‖ ≤ ‖ρ‖ :=
  quarter_bound dim (AB + k) (MB + 3 * k) (MB + 3 * k + 1) (MB + 3 * k + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ρ

theorem junk_bound (dim AB MB : Nat) (ha : AB + 3 ≤ MB) (hr : MB + 9 ≤ dim)
    (ρ : DensityMat dim) : ‖HRegion.junk dim AB MB ρ‖ ≤ ‖ρ‖ := by
  have hl := fun k hk ↦ leaf_bound dim AB MB k hk ha hr
  rw [HRegion.junk, Function.comp_apply, Function.comp_apply]
  exact (hl 2 (by omega) _).trans ((hl 1 (by omega) _).trans (hl 0 (by omega) ρ))

theorem junk_lipschitz (dim AB MB : Nat) (ha : AB + 3 ≤ MB) (hr : MB + 9 ≤ dim)
    (σ τ : DensityMat dim) :
    ‖HRegion.junk dim AB MB σ - HRegion.junk dim AB MB τ‖ ≤ ‖σ - τ‖ := by
  have hl (k : Nat) (hk : k < 3) (s t : DensityMat dim) :
      ‖HRegion.leafJunk dim AB MB k s - HRegion.leafJunk dim AB MB k t‖ ≤ ‖s - t‖ :=
    ResourceContraction.quarter_lipschitz dim (AB + k) (MB + 3 * k)
      (MB + 3 * k + 1) (MB + 3 * k + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s t
  simp only [HRegion.junk, Function.comp_apply]
  exact (hl 2 (by omega) _ _).trans ((hl 1 (by omega) _ _).trans (hl 0 (by omega) σ τ))

theorem single (dim D Q AB MB M : Nat) (hQ : Q < D) (hDA : D ≤ AB)
    (hAR : AB + 3 ≤ MB) (hRM : MB + 9 ≤ M) (hM : M < dim) :
    ApproximateRegionComposition.Capsule dim D M MB (MB + 9)
      (HRegion.command dim Q AB MB M) (Com.embedU (BaseUCom.H Q))
      (HRegion.junk dim AB MB) 0 1 1 1 :=
  of_exact (HRegionCapsules.single dim D Q AB MB M hQ hDA hAR hRM hM)
    (unitary_bound (BaseUCom.H Q) (.app1 (by omega)))
    (junk_bound dim AB MB hAR (by omega)) (junk_lipschitz dim AB MB hAR (by omega))

#verify_clean of_exact
#verify_clean junk_bound
#verify_clean junk_lipschitz
#verify_clean single

end FormalRV.QParamSpecPPM.ContractiveHRegion
