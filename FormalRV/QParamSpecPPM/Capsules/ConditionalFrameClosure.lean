import FormalRV.QParamSpecPPM.Capsules.ConditionalCapsule
import FormalRV.QParamSpecPPM.Capsules.QuarterFrameClosure

/-!
# Frame closure of conditional gadget junk

This module proves strong data-marginal closure and future-resource cleanliness for conditional gadget
junk (`projected_clean`, `frameClosed`, `preserves_clean`). The guarding record is erased with the other
resources, so its dephasing does not alter data.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ConditionalFrameClosure

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.ConditionalCapsule FormalRV.QParamSpecPPM.QuarterFrameClosure
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.JunkForget
open FormalRV.QParamSpec.QParamSpec.Meaning

theorem projected_clean {dim r : Nat} {W : List Nat} (hr : r ∉ W)
    (b : Bool) {ρ : DensityMat dim} (hρ : CleanOn dim W ρ) :
    CleanOn dim W (BaseUCom.proj r dim b * ρ * BaseUCom.proj r dim b) := by
  intro w hw
  exact suppAt_proj_other (fun he : r = w => hr (he.symm ▸ hw)) b (hρ w hw)

/-- A conditional child with a closed data frame also closes its parent's data frame. -/
theorem frameClosed {dim r : Nat} {data clean : List Nat}
    {J : DensityMat dim → DensityMat dim}
    (hJ : FrameClosedOn dim data clean J)
    (hr : r < dim) (hrdata : r ∉ data) (hrclean : r ∉ clean) :
    FrameClosedOn dim data clean (conditionalJ r J) := by
  intro ρ hρ
  have hp := projected_clean hrclean true hρ
  have hm : r ∈ restWires dim data := by simp [restWires, hr, hrdata]
  change forgetRest dim (restWires dim data)
    (J (BaseUCom.proj r dim true * ρ * BaseUCom.proj r dim true) +
      BaseUCom.proj r dim false * ρ * BaseUCom.proj r dim false) = _
  rw [forgetRest_add, hJ _ hp, ← forgetRest_add]
  simpa only [conjBy, BaseUCom.proj_conjTranspose] using!
    forgetRest_dephase dim r (restWires dim data) hm ρ

/-- Untaken-branch identity and child preservation keep every future fresh record clean. -/
theorem preserves_clean {dim r : Nat} {W : List Nat} {J : DensityMat dim → DensityMat dim}
    (hJ : ∀ ρ, CleanOn dim W ρ → CleanOn dim W (J ρ)) (hr : r ∉ W)
    {ρ : DensityMat dim} (hρ : CleanOn dim W ρ) :
    CleanOn dim W (conditionalJ r J ρ) := by
  have ht := hJ _ (projected_clean hr true hρ)
  have hf := projected_clean hr false hρ
  intro w hw
  exact suppAt_add (ht w hw) (hf w hw)

#verify_clean FormalRV.QParamSpecPPM.ConditionalFrameClosure.frameClosed
#verify_clean FormalRV.QParamSpecPPM.ConditionalFrameClosure.preserves_clean

end FormalRV.QParamSpecPPM.ConditionalFrameClosure
