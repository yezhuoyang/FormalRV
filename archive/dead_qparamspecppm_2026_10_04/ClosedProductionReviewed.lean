import FormalRV.QParamSpecPPM.ClosedProductionOutcomes
import FormalRV.QParamSpecPPM.SpecErrorReflection

/-! Connect generated closed-recursion compilation and both source semantic columns to an independently
reparsed, kernel-reviewed target row. The row's actual quantum and probability expressions
are the conclusion. Completeness of written check names is kept distinct from proving every
check's meaning: classical-support, resource and SSA obligations are still separate. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ApproximateOutcomes FormalRV.QParamSpecPPM.ClassicalExecution
open FormalRV.QParamSpecPPM.ScopedProductionCore (sourceCommand)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

theorem Generated.reviewed_semantic_source
    {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (g : Generated ctx sf src rawGs saved) (env : VarEnv) (h : g.draft.conditions env)
    {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    (de : DefEnv) (F : Nat) (sc : Ctx)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (ho : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      approxSpecOutcomesOf source sourceProbability de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source
      (SpecErrorEmission.compilerOption compiler) continuity ctx.D (g.draft.guards env)
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      (g.draft.bounds env).junkAmp)
    (hp : GuardedOutcomeTransport.Inputs de F sc ctx.dim source probabilityCompiler
      sourceProbability ctx.D (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.guards env) (g.draft.bounds env).error)
    (hsafe : ∀ r ∈ g.draft.guards env, Safe r
      (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 src)) :
    ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ S actual : BaseCom ctx.dim,
        PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
        ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env saved = some actual ∧
        SpecErrorResolved.approxSpecTriple target de F sc ctx.dim actual ∧
        approxSpecOutcomesOf target targetProbability de F sc ctx.dim actual := by
  obtain ⟨S, actual, hS, ha, hq, hout⟩ := g.semantic_source env h de F sc source
    (SpecErrorEmission.compilerOption compiler) probabilityCompiler sourceProbability
    continuity hs ho hi hp hsafe
  refine ⟨reviewed.sameClauses, reviewed.eight_obligations, S, actual, hS, ha, ?_, ?_⟩
  · simpa only [reviewed.transformation] using hq
  · simpa only [reviewed.transformation, reviewed.probability_transformation] using hout

/-- Source `.prog` resource counts and emitted PPM resource counts need not agree. Reuse
the original source semantic columns through clause equality, explicitly retaining the whole
source postcondition including its approximation error. A weakened or dropped source error
cannot pass `post`; the independent resource column is not assumed correct. -/
theorem Generated.reviewed_prog_source
    {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (g : Generated ctx sf src rawGs saved) (env : VarEnv) (h : g.draft.conditions env)
    {prog source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (same : ApproximateSpec.SameClauses prog source) (post : prog.ensures = source.ensures)
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    (de : DefEnv) (F : Nat) (sc : Ctx)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple prog de F sc ctx.dim S)
    (ho : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      approxSpecOutcomesOf prog sourceProbability de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source
      (SpecErrorEmission.compilerOption compiler) continuity ctx.D (g.draft.guards env)
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      (g.draft.bounds env).junkAmp)
    (hp : GuardedOutcomeTransport.Inputs de F sc ctx.dim source probabilityCompiler
      sourceProbability ctx.D (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.guards env) (g.draft.bounds env).error)
    (hsafe : ∀ r ∈ g.draft.guards env, Safe r
      (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 src)) :
    ApproximateSpec.SameClauses prog target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ S actual : BaseCom ctx.dim,
        PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
        ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env saved = some actual ∧
        SpecErrorResolved.approxSpecTriple target de F sc ctx.dim actual ∧
        approxSpecOutcomesOf target targetProbability de F sc ctx.dim actual := by
  have hq : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S := by
    intro S hS
    simpa only [SpecErrorResolved.approxSpecTriple, ← same.binders, ← same.assumes, ← post]
      using hs S hS
  have hout : ∀ S : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
        approxSpecOutcomesOf source sourceProbability de F sc ctx.dim S := by
    intro S hS
    simpa only [approxSpecOutcomesOf, ← same.binders, ← same.requires, ← same.assumes,
      ← same.outcomes] using ho S hS
  obtain ⟨hc, hn, result⟩ := g.reviewed_semantic_source env h reviewed de F sc hq hout hi hp hsafe
  exact ⟨⟨same.binders.trans hc.binders, same.requires.trans hc.requires,
    same.assumes.trans hc.assumes, same.postKet.trans hc.postKet,
    same.postCreg.trans hc.postCreg, same.outcomes.trans hc.outcomes⟩, hn, result⟩

#verify_clean FormalRV.QParamSpecPPM.ClosedProductionFrontend.Generated.reviewed_semantic_source
#verify_clean FormalRV.QParamSpecPPM.ClosedProductionFrontend.Generated.reviewed_prog_source

end FormalRV.QParamSpecPPM.ClosedProductionFrontend

