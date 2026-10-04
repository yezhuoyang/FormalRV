import FormalRV.QParamSpecPPM.Regions.RegionComposition

/-! Changing only the channel model of an already checked region certificate. -/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpecPPM.Junk

theorem Capsule.congr {dim D M lo hi : Nat} {P S P' S' : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (h : Capsule dim D M lo hi P S J)
    (hP : ∀ ρ, c_eval P' ρ = c_eval P ρ) (hS : ∀ ρ, c_eval S' ρ = c_eval S ρ)
    (hf : ∀ w, D≤w → ComFresh w S') : Capsule dim D M lo hi P' S' J :=
  ⟨h.ordered, h.record_after, h.record_before, h.syndrome_lt,
    fun ρ hρ => by rw [hP, hS]; exact h.lowering ρ hρ,
    hf, h.commutes, h.preserves_future, h.frame, h.resource_local⟩

#verify_clean Capsule.congr
end FormalRV.QParamSpecPPM.RegionComposition
