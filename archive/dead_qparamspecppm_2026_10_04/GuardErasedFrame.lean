import FormalRV.QParamSpecPPM.GuardedRegionComposition
import FormalRV.QParamSpecPPM.PostconditionLocality

/-! A postcondition may erase classical guards. Projector locality then removes the
classical-input restriction from its marginal frame, without assuming linearity of junk. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardErasedFrame

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.RetainedConditionalFrame
open FormalRV.QParamSpecPPM.ConditionalFrameClosure
open FormalRV.QParamSpecPPM.QuarterFrameClosure
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.JunkForget

theorem eliminate (dim : Nat) (data clean : List Nat)
    (J : DensityMat dim → DensityMat dim) (guards : List Nat) :
    (∀ r ∈ guards, r < dim ∧ r ∉ clean ∧ r ∉ data ∧
      ∀ b, ResourceLocal (BaseUCom.proj r dim b) J) →
    (∀ ρ, CleanOn dim clean ρ → ClassicalOn dim guards ρ →
      forgetRest dim (restWires dim data) (J ρ) = forgetRest dim (restWires dim data) ρ) →
    FrameClosedOn dim data clean J := by
  induction guards with
  | nil =>
    intro _ hf ρ hc
    exact hf ρ hc (by intro r hr; cases hr)
  | cons r rs ih =>
    intro hi hf ρ hc
    have hr := hi r (by simp)
    apply ih (fun w hw ↦ hi w (List.mem_cons_of_mem r hw)) ?_ ρ hc
    intro σ hs ht
    have hp (b : Bool) := hf (BaseUCom.proj r dim b * σ * BaseUCom.proj r dim b)
      (projected_clean hr.2.1 b hs) (by
        intro w hw
        rcases List.mem_cons.mp hw with hw | hw
        · subst w
          exact classical_of_supported (suppAt_of_proj dim r b σ)
        · exact ClassicalRead.projected_classical (hi w (List.mem_cons_of_mem r hw)).1 b
            (ht w hw))
    have split (τ : DensityMat dim) :
        forgetRest dim (restWires dim data) τ =
          forgetRest dim (restWires dim data)
            (BaseUCom.proj r dim true * τ * BaseUCom.proj r dim true) +
          forgetRest dim (restWires dim data)
            (BaseUCom.proj r dim false * τ * BaseUCom.proj r dim false) := by
      have hm : r ∈ restWires dim data := by simp [restWires, hr.1, hr.2.2.1]
      simpa only [conjBy, BaseUCom.proj_conjTranspose, forgetRest_add] using
        (forgetRest_dephase dim r (restWires dim data) hm τ).symm
    have hlocal (b : Bool) :
        BaseUCom.proj r dim b * J σ * BaseUCom.proj r dim b =
          J (BaseUCom.proj r dim b * σ * BaseUCom.proj r dim b) := by
      simpa only [BaseUCom.proj_conjTranspose] using hr.2.2.2 b σ
    rw [split (J σ), hlocal true, hlocal false, hp true, hp false]
    exact (split σ).symm

theorem frame {dim D M lo hi : Nat} {guards data : List Nat}
    {Cp Cs : BaseCom dim} {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (region : Capsule dim D M lo hi guards Cp Cs J ε K L B)
    (hd : ∀ w ∈ data, w < D) (hg : ∀ r ∈ guards, r ∉ data) :
    FrameClosedOn dim data (RegionComposition.pool M lo hi) J := by
  apply eliminate dim data _ J guards ?_ (region.frame data hd)
  intro r hr
  have hrD := region.guards_lt r hr
  refine ⟨hrD.trans region.dimension, region.pool_excludes hrD region.record_after, hg r hr, ?_⟩
  intro b
  apply region.resource_local
  · intro w hw
    exact FormalRV.QParamPPM.GenericQuarterChannel.pad_commutesAt (by omega) _
  · intro w hw b'
    exact (ClassicalRead.projectors_commute dim r w b b' (hrD.trans region.dimension)).symm

#verify_clean eliminate
#verify_clean frame

end FormalRV.QParamSpecPPM.GuardErasedFrame
