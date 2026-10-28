import FormalRV.QParamSpecPPM.Regions.ApproximateRegionComposition

/-!
# Congruence of approximate capsules in the target channel

This module proves `Capsule.target_congr`: replacing an implemented channel by an exactly equal channel
on the capsule's clean domain preserves its error, amplification bounds and all resource and frame
obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ApproximateRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.RegionComposition

theorem Capsule.target_congr {dim D M lo hi : Nat} {P Q S : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (h : Capsule dim D M lo hi P S J ε K L B)
    (he : ∀ ρ, CleanOn dim (pool M lo hi) ρ → c_eval Q ρ = c_eval P ρ) :
    Capsule dim D M lo hi Q S J ε K L B := by
  refine { h with lowering := ?_, command_preserves := ?_, target_bound := ?_ }
  · intro ρ hρ
    rw [he ρ hρ]
    exact h.lowering ρ hρ
  · intro a b ha hb ρ hρ hv
    rw [he ρ hρ]
    exact h.command_preserves a b ha hb ρ hρ hv
  · intro ρ hρ
    rw [he ρ hρ]
    exact h.target_bound ρ hρ

#verify_clean Capsule.target_congr

end FormalRV.QParamSpecPPM.ApproximateRegionComposition
