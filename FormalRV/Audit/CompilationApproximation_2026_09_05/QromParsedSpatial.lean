import FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumGeometry
import FormalRV.Audit.CompilationApproximation_2026_09_05.RestoredLookupSpecs
import FormalRV.QParamSpecPPM.ExactSourceSpec
import FormalRV.QParamSpecPPM.SpatialGuardedSpec
import FormalRV.QParamSpecPPM.BandWireBounds

/-! Wire and input obligations for the actual parsed Lookup quantum row at every depth.
The original binders and amplitude family are interpreted directly. Scalar wire bounds
replace state-vector cleanliness and guard-invisibility obligations. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry RestoredLookupSpecs

def values (p : Parameters) : VarEnv :=
  [("d",value p.depth),("W",value p.width),("addrBase",value p.addr),("ancBase",value p.anc),
    ("posBase",value p.pos),("posStride",value p.stride),("segLen",value p.segLen),
    ("segStride",value p.segStride),("ctlW",value p.ctl),("base",value p.tableBase),
    ("tOff",value p.tableOff),("cb",value p.cb)]

theorem parameters_pin (p : Parameters) : values p =
    ClosedQromData.lookup_source.params.zip (p.args.map (fun e ↦ e.eval [] [])) := by
  qppm_kernel_rfl

def specContext (dim : Nat) (p : Parameters) (ae : ArrEnv) : Ctx :=
  { Obligation.ctxOfEnv dim (values p) with
    arrs := ae.map (fun (name,entries) ↦ (name,fun j ↦ (entries j : ℂ))) }

def boundContext (dim : Nat) (p : Parameters) (ae : ArrEnv) (y u : Nat)
    (amplitude : Nat → ℂ) : Ctx :=
  { ((specContext dim p ae).withVar "y" (y : ℂ)).withVar "u" (u : ℂ) with
    amps := [("α",amplitude)] }

def pre : Assertion := segmentSource.assumes.getD default
def post : Assertion := segmentSource.ensures.getD default

theorem same_wires (de : DefEnv) (fuel : Nat) (c : Ctx) :
    Assertion.wires de fuel c pre = Assertion.wires de fuel c post := rfl

theorem wires_below (dim fuel dataEnd D y u : Nat) (p : Parameters) (ae : ArrEnv)
    (amplitude : Nat → ℂ) (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos + value p.stride*value p.width ≤ dataEnd) :
    ∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim p ae y u amplitude) pre,
      w < dataEnd := by
  have ha := hgeo.addr_anc
  have hc := hgeo.anc_ctl
  have ht := hgeo.ctl_bound
  intro w hw
  simp [pre,segmentSource,Assertion.wires,Ket.wires,Writer.wires] at hw
  obtain ⟨k,hk,hw⟩ := hw
  rcases hw with hw | hw | hw | hw
  · have h := BandWireBounds.range _ _ _ _ _ _ hw
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar,Ctx.lookupVar,
      SExpr.evalF,toN,toI] at h
    omega
  · have h := BandWireBounds.strided _ _ _ _ _ _ _ hw
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar,Ctx.lookupVar,
      SExpr.evalF,toN,toI] at h
    norm_cast at h
    simp only [Int.floor_natCast] at h
    omega
  · have h := BandWireBounds.range _ _ _ _ _ _ hw
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar,Ctx.lookupVar,
      SExpr.evalF,toN,toI] at h
    omega
  · simp [Band.wires,boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar,
      Ctx.lookupVar,SExpr.evalF,toN,toI] at hw
    omega

theorem exact_spatial (dim fuel dataEnd D : Nat) (p : Parameters) (ae : ArrEnv)
    (guards : List Nat) (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd)
    (hguards : ∀ r ∈ guards, value p.cb ≤ r) :
    ExactSourceSpec.SpatialInputs sourceDefs fuel (specContext dim p ae) segmentSource none
      D guards 0 := by
  have hD : dataEnd ≤ D := by
    have := hgeo.public_start
    have := hgeo.public_end
    omega
  unfold ExactSourceSpec.SpatialInputs
  change ∀ y : Nat, _ → ∀ u : Nat, _ → ∀ amplitude : Nat → ℂ, _
  intro y hy u hu amplitude
  change ErrorDefinitions.wellFormed sourceDefs fuel (boundContext dim p ae y u amplitude)
      { post with err := none } ∧
    ApproximateSpec.errorValue sourceDefs fuel (boundContext dim p ae y u amplitude) post = 0 ∧
    0 ≤ ApproximateSpec.errorValue sourceDefs fuel (boundContext dim p ae y u amplitude)
      { post with err := none } ∧
    (∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim p ae y u amplitude) pre, w < D) ∧
    PostconditionLocality.postWiresBelow sourceDefs fuel (boundContext dim p ae y u amplitude)
      D post ∧ GuardErasedSpec.Avoids sourceDefs fuel (boundContext dim p ae y u amplitude)
        guards post
  have hw := wires_below dim fuel dataEnd D y u p ae amplitude hgeo hpos
  refine ⟨?_,rfl,?_,?_,?_,?_⟩
  · apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed,ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorInputsSupplied,ApproximateSpec.errorValue]
  · simp [ApproximateSpec.errorValue]
  · exact fun w hm ↦ lt_of_lt_of_le (hw w hm) hD
  · change ∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim p ae y u amplitude) post,
      w < D
    rw [← same_wires]
    exact fun w hm ↦ lt_of_lt_of_le (hw w hm) hD
  · change ∀ r ∈ guards, r ∉ Assertion.wires sourceDefs fuel
      (boundContext dim p ae y u amplitude) post
    rw [← same_wires]
    intro r hr hm
    have := hguards r hr
    have := hgeo.public_start
    have := hw r hm
    omega

#verify_clean parameters_pin
#verify_clean same_wires
#verify_clean wires_below
#verify_clean exact_spatial

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial
