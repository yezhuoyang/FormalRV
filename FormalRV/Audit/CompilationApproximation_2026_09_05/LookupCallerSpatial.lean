import FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial

/-! The independently parsed coherent and root quantum rows reuse the segment wire proof.
Their arbitrary amplitude families and original pre/post assertions are retained. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerSpatial

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromQuantumGeometry RestoredLookupSpecs
open QromParsedSpatial (specContext)

def source (isRoot : Bool) : SpecBlock := if isRoot then programSource else coherentSource
def pre (isRoot : Bool) : Assertion := (source isRoot).assumes.getD default
def post (isRoot : Bool) : Assertion := (source isRoot).ensures.getD default

def boundContext (dim : Nat) (p : Parameters) (ae : ArrEnv) (y : Nat)
    (amplitude : Nat → ℂ) : Ctx :=
  { (specContext dim p ae).withVar "y" (y : ℂ) with amps := [("α",amplitude)] }

theorem no_error (isRoot : Bool) : (post isRoot).err = none := by cases isRoot <;> rfl
theorem general_ket (isRoot : Bool) : Assertion.asWriter (post isRoot) = none := by
  cases isRoot <;> rfl

theorem same_wires (isRoot : Bool) (de : DefEnv) (fuel : Nat) (c : Ctx) :
    Assertion.wires de fuel c (pre isRoot) = Assertion.wires de fuel c (post isRoot) := by
  cases isRoot <;> rfl

theorem wire_pin (isRoot : Bool) (dim fuel y : Nat) (p : Parameters) (ae : ArrEnv)
    (amplitude : Nat → ℂ) :
    Assertion.wires sourceDefs fuel (boundContext dim p ae y amplitude) (pre isRoot) =
      Assertion.wires sourceDefs fuel (QromParsedSpatial.boundContext dim p ae y 0 amplitude)
        QromParsedSpatial.pre := by
  cases isRoot <;>
    simp [pre,source,programSource,coherentSource,QromParsedSpatial.pre,segmentSource,
      Assertion.wires,Ket.wires,Writer.wires,Band.wires,boundContext,QromParsedSpatial.boundContext,
      specContext,Obligation.ctxOfEnv,QromParsedSpatial.values,Ctx.withVar,Ctx.lookupVar,
      SExpr.evalF,toN,toI]

theorem exact_spatial (isRoot : Bool) (dim fuel dataEnd D : Nat) (p : Parameters) (ae : ArrEnv)
    (guards : List Nat) (hgeo : Geometry dataEnd D p)
    (hpos : value p.pos+value p.stride*value p.width ≤ dataEnd)
    (hguards : ∀ r ∈ guards, value p.cb ≤ r) :
    ExactSourceSpec.SpatialInputs sourceDefs fuel (specContext dim p ae) (source isRoot) none
      D guards 0 := by
  have hD : dataEnd ≤ D := by
    have := hgeo.public_start
    have := hgeo.public_end
    omega
  have hbind : (source isRoot).binders = coherentSource.binders := by cases isRoot <;> rfl
  have hpre : (source isRoot).assumes = some (pre isRoot) := by cases isRoot <;> rfl
  have hpost : (source isRoot).ensures = some (post isRoot) := by cases isRoot <;> rfl
  unfold ExactSourceSpec.SpatialInputs
  rw [hbind,hpre,hpost]
  change ∀ y : Nat, _ → ∀ amplitude : Nat → ℂ, _
  intro y hy amplitude
  change ErrorDefinitions.wellFormed sourceDefs fuel (boundContext dim p ae y amplitude)
      { post isRoot with err := none } ∧
    ApproximateSpec.errorValue sourceDefs fuel (boundContext dim p ae y amplitude)
      (post isRoot) = 0 ∧
    0 ≤ ApproximateSpec.errorValue sourceDefs fuel (boundContext dim p ae y amplitude)
      { post isRoot with err := none } ∧
    (∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim p ae y amplitude) (pre isRoot),
      w < D) ∧
    PostconditionLocality.postWiresBelow sourceDefs fuel (boundContext dim p ae y amplitude)
      D (post isRoot) ∧ GuardErasedSpec.Avoids sourceDefs fuel (boundContext dim p ae y amplitude)
        guards (post isRoot)
  have hw : ∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim p ae y amplitude)
      (pre isRoot), w < dataEnd := by
    rw [wire_pin]
    exact QromParsedSpatial.wires_below dim fuel dataEnd D y 0 p ae amplitude hgeo hpos
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed,ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorInputsSupplied,ApproximateSpec.errorValue]
  · simp only [ApproximateSpec.errorValue,no_error]
  · simp [ApproximateSpec.errorValue]
  · exact fun w hm ↦ lt_of_lt_of_le (hw w hm) hD
  · simp only [PostconditionLocality.postWiresBelow,general_ket]
    change ∀ w ∈ Assertion.wires sourceDefs fuel (boundContext dim p ae y amplitude)
      (post isRoot), w < D
    rw [← same_wires]
    exact fun w hm ↦ lt_of_lt_of_le (hw w hm) hD
  · simp only [GuardErasedSpec.Avoids,general_ket]
    change ∀ r ∈ guards, r ∉ Assertion.wires sourceDefs fuel
      (boundContext dim p ae y amplitude) (post isRoot)
    rw [← same_wires]
    intro r hr hm
    have := hguards r hr
    have := hgeo.public_start
    have := hw r hm
    omega

#verify_clean no_error
#verify_clean general_ket
#verify_clean same_wires
#verify_clean wire_pin
#verify_clean exact_spatial

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerSpatial
