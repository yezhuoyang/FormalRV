import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction
import FormalRV.QParamSpecPPM.SpecInputCongruence
import FormalRV.QParamSpecPPM.SpecErrorReflection
import FormalRV.QParamSpecPPM.ExactSourceSpec
import FormalRV.QParamSpecPPM.BandWireBounds
import FormalRV.QParamSpecPPM.ExactResolvedSpec
import FormalRV.QParamSpec.DefEnvCongr

/-! Source and saved quantum rows for the actual Gidney2025 readout/reset gadgets.
Input equivalence is semantic: the source spells out a zero output band which the saved
row leaves at the canonical zero background. The outcome-probability column is separate. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutSpecs

open FormalRV.Framework FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.FromProg
open GidneyReadoutProduction

qparmspec_def mxSource from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "mxDescending"
qparmspec_def mzSource from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "mzDescending"
qparmspec_defs sourceDefs from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
qppm_compilation_def mxTarget from
  "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mxDescending"
qppm_compilation_def mzTarget from
  "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mzDescending"

open Lean Elab Command in
run_elab do
  for name in [``mxSource,``mzSource,``mxTarget,``mzTarget] do
    enableRealizationsForConst name

def sourceSpec (xBasis : Bool) : SpecBlock := if xBasis then mxSource else mzSource
def targetSpec (xBasis : Bool) : SpecBlock := if xBasis then mxTarget else mzTarget
def targetDefs (xBasis : Bool) : DefEnv := if xBasis then mxTarget_defs else mzTarget_defs
def specContext (dim n : Nat) : Ctx := Obligation.ctxOfEnv dim (parameters n)
def boundContext (dim n x : Nat) : Ctx := (specContext dim n).withVar "x" (x : ℂ)
def pre : Assertion := mxSource.assumes.getD default
def post : Assertion := mxSource.ensures.getD default

theorem definitions (xBasis : Bool) (de de' : DefEnv) (F : Nat) (sc : Ctx) (dim : Nat)
    (actual : BaseCom dim) :
    SpecErrorResolved.approxSpecTriple (targetSpec xBasis) de F sc dim actual ↔
      SpecErrorResolved.approxSpecTriple (targetSpec xBasis) de' F sc dim actual := by
  have hno : ∀ post, (targetSpec xBasis).ensures = some post → post.err = none := by
    cases xBasis <;> intro post hp <;> cases hp <;> rfl
  rw [ExactResolvedSpec.iff_original _ _ _ _ _ _ hno,
    ExactResolvedSpec.iff_original _ _ _ _ _ _ hno]
  apply DefCongr.specTriple_defEnv_congr de de' []
    (by simp [DefCongr.DefAgreeOn]) (by simp [DefCongr.DefClosedOn])
  cases xBasis <;> intro name hn <;>
    simp [targetSpec,mxTarget,mzTarget,DefCongr.SpecBlock.appsOf,DefCongr.bindersAppsOf,
      DefCongr.Assertion.appsOf,DefCongr.Ket.appsOf,DefCongr.Writer.appsOf,
      DefCongr.Band.appsOf,DefCongr.SExpr.appsOf] at hn

theorem obligations : CompilationChecks.complete mxTarget_checks = true ∧
    CompilationChecks.complete mzTarget_checks = true := by decide

theorem source_fields (xBasis : Bool) :
    (sourceSpec xBasis).binders = mxSource.binders ∧
    (sourceSpec xBasis).assumes = some pre ∧ (sourceSpec xBasis).ensures = some post := by
  cases xBasis <;> exact ⟨rfl,rfl,rfl⟩

theorem preserved_fields (xBasis : Bool) :
    (targetSpec xBasis).binders = (sourceSpec xBasis).binders ∧
    (targetSpec xBasis).requires = (sourceSpec xBasis).requires ∧
    (targetSpec xBasis).ensures = (sourceSpec xBasis).ensures ∧
    (targetSpec xBasis).outcomes = (sourceSpec xBasis).outcomes := by
  cases xBasis <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem input_same (xBasis : Bool) (de : DefEnv) (F : Nat) (sc : Ctx) (dim : Nat) :
    ApproximateSpec.inputDensity de F sc dim
        ((sourceSpec xBasis).assumes.getD default) =
      ApproximateSpec.inputDensity de F sc dim
        ((targetSpec xBasis).assumes.getD default) := by
  cases xBasis <;>
    simp only [sourceSpec,targetSpec,Bool.false_eq_true,if_false,if_true,
      mxSource,mzSource,mxTarget,mzTarget,Option.getD_some,
      ApproximateSpec.inputDensity,Assertion.toVec,SpecInputCongruence.prepend_zero]

theorem saved_quantum (xBasis : Bool) (de : DefEnv) (F : Nat) (sc : Ctx) (dim : Nat)
    (actual : BaseCom dim)
    (hs : SpecErrorResolved.approxSpecTriple
      (SpecErrorEmission.block none (.lit 1) (sourceSpec xBasis)) de F sc dim actual) :
    SpecErrorResolved.approxSpecTriple (targetSpec xBasis) de F sc dim actual := by
  apply SpecInputCongruence.quantum_pre _ _ de F sc dim actual
      (by cases xBasis <;> rfl) (by cases xBasis <;> rfl) _ hs
  cases xBasis <;> change ∀ x : Nat, _ → _
  all_goals
    intro x hx
    first
    | exact input_same false de F (sc.withVar "x" (x : ℂ)) dim
    | exact input_same true de F (sc.withVar "x" (x : ℂ)) dim

theorem pre_wires (dim n x F : Nat) :
    ∀ w ∈ Assertion.wires sourceDefs F (boundContext dim n x) pre, w < 2*n := by
  intro w hw
  simp [pre,mxSource,Assertion.wires,Ket.wires,Writer.wires] at hw
  rcases hw with hw | hw
  · have h := BandWireBounds.range _ _ _ _ _ _ hw
    simp [boundContext,specContext,Obligation.ctxOfEnv,parameters,Ctx.withVar,
      Ctx.lookupVar,SExpr.evalF,toN,toI] at h
    rw [two_mul]
    exact_mod_cast h
  · have h := BandWireBounds.strided _ _ _ _ _ _ _ hw
    simp [boundContext,specContext,Obligation.ctxOfEnv,parameters,Ctx.withVar,
      Ctx.lookupVar,SExpr.evalF,toN,toI] at h
    omega

theorem post_wires (dim n x F : Nat) :
    ∀ w ∈ Assertion.wires sourceDefs F (boundContext dim n x) post, w < n := by
  intro w hw
  simp [post,mxSource,Assertion.wires,Ket.wires,Writer.wires] at hw
  have h := BandWireBounds.strided _ _ _ _ _ _ _ hw
  simpa [boundContext,specContext,Obligation.ctxOfEnv,parameters,Ctx.withVar,
    Ctx.lookupVar,SExpr.evalF,toN,toI] using h

theorem spatial (xBasis : Bool) (dim n F : Nat) (ae : FormalRV.Shor.Program.GateLang.ArrEnv) :
    ExactSourceSpec.SpatialInputs sourceDefs F (specContext dim n) (sourceSpec xBasis) none
      (2*n) ((generated xBasis dim n ae).draft.guards (parameters n)) 0 := by
  unfold ExactSourceSpec.SpatialInputs
  rw [(source_fields xBasis).1,(source_fields xBasis).2.1,(source_fields xBasis).2.2]
  change ∀ x : Nat, _ → _
  intro x hx
  change ErrorDefinitions.wellFormed sourceDefs F (boundContext dim n x)
      { post with err := none } ∧
    ApproximateSpec.errorValue sourceDefs F (boundContext dim n x) post = 0 ∧
    0 ≤ ApproximateSpec.errorValue sourceDefs F (boundContext dim n x)
      { post with err := none } ∧
    (∀ w ∈ Assertion.wires sourceDefs F (boundContext dim n x) pre, w < 2*n) ∧
    PostconditionLocality.postWiresBelow sourceDefs F (boundContext dim n x) (2*n) post ∧
    GuardErasedSpec.Avoids sourceDefs F (boundContext dim n x)
      ((generated xBasis dim n ae).draft.guards (parameters n)) post
  refine ⟨?_,rfl,?_,pre_wires dim n x F,?_,?_⟩
  · apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed,ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorInputsSupplied,ApproximateSpec.errorValue]
  · simp [ApproximateSpec.errorValue]
  · exact fun w hw ↦ (post_wires dim n x F w hw).trans_le (by omega)
  · intro r hr hw
    have := guards_above xBasis dim n ae r hr
    have := post_wires dim n x F r hw
    omega

#verify_clean definitions
#verify_clean obligations
#verify_clean source_fields
#verify_clean preserved_fields
#verify_clean input_same
#verify_clean saved_quantum
#verify_clean pre_wires
#verify_clean post_wires
#verify_clean spatial

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutSpecs
