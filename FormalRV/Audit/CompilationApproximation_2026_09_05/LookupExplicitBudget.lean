import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupContinuityExpression
import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerApproximate

/-! Discharge the written continuity expression under the actual source binders. Nonzero
inherited error remains in the source theorem; it is not assumed to vanish in this proof. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitBudget

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open QromTargetParameters QromSourceCallFacts QromAllDepthScoping QromAllDepthAllocation
open QromParsedSpatial (specContext values)
open LookupCallerSpatial (boundContext post)
open LookupContinuityExpression RestoredLookupSpecs

theorem caller (dim M mb F d : Nat) (ae : ArrEnv) (p : Parameters)
    (hd : QromSourceCallFacts.value p.depth = d) (B : ℝ)
    (hB : B ≤ (576 : ℝ)^sites d (QromSourceCallFacts.value p.width))
    (hr : mb+slots d (QromSourceCallFacts.value p.width) ≤ M) (hm : M < dim)
    (sourceError : Option SExpr) :
    GuardErasedSpec.BudgetInputs sourceDefs F (specContext dim p ae)
      (LookupCallerApproximate.sourceWithError sourceError) none continuity 0
      (B * ExactChannelBounds.factor (resetChain dim (RegionComposition.pool M mb
        (mb+slots d (QromSourceCallFacts.value p.width))))) := by
  unfold GuardErasedSpec.BudgetInputs
  change ∀ y : Nat, _ → ∀ amplitude : Nat → ℂ, _
  intro y hy amplitude
  change ErrorDefinitions.wellFormed sourceDefs F (boundContext dim p ae y amplitude)
      { post true with err := none } ∧
    ErrorDefinitions.wellFormed sourceDefs F (boundContext dim p ae y amplitude)
      { post true with err := some continuity } ∧
    0 ≤ ApproximateSpec.errorValue sourceDefs F (boundContext dim p ae y amplitude)
      { post true with err := none } ∧
    _ ≤ (SExpr.evalF sourceDefs F (boundContext dim p ae y amplitude) continuity).re
  have hdepth : (boundContext dim p ae y amplitude).lookupVar "d" = (d : ℂ) := by
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar,Ctx.lookupVar,hd]
  have hwidth : (boundContext dim p ae y amplitude).lookupVar "W" =
      (QromSourceCallFacts.value p.width : ℂ) := by
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar,Ctx.lookupVar]
  have hds : "d" ∈ (boundContext dim p ae y amplitude).vars.map Prod.fst := by
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar]
  have hWs : "W" ∈ (boundContext dim p ae y amplitude).vars.map Prod.fst := by
    simp [boundContext,specContext,Obligation.ctxOfEnv,values,Ctx.withVar]
  refine ⟨?_,wellFormed _ _ _ _ d _ hdepth hwidth hds hWs,?_,?_⟩
  · apply ErrorDefinitions.wellFormed_of_old
    norm_num [ApproximateSpec.errorWellFormed,ApproximateSpec.errorArraysBound,
      ApproximateSpec.errorInputsSupplied,ApproximateSpec.errorValue]
  · simp [ApproximateSpec.errorValue]
  · rw [LookupContinuityExpression.value _ _ _ d _ hdepth hwidth]
    exact reset_bound dim M mb d _ B hB hr hm

#verify_clean caller

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupExplicitBudget
