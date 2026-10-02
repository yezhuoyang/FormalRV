import FormalRV.QParamSpecPPM.ClosedProductionSemantics
import FormalRV.QParamSpecPPM.GuardErasedSpec

/-! Transport arbitrary quantum postconditions, including superpositions, through generated
closed-recursion certificates. Actual execution, reviewed rows and both approximation terms
remain explicit. This endpoint proves the quantum column; other columns are independent. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.general_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de fuel c ctx.dim S)
    (hi : GuardErasedSpec.Inputs de fuel c ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error ((g.draft.bounds env).junkAmp *
        ExactChannelBounds.factor (resetChain ctx.dim
          (pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de fuel c ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have lower : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_source de fuel c ctx.dim source compiler continuity S actual
      (fun _ ↦ J ∘ forgetRest ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env)))
      (hs S pk.source.source) (GuardErasedSpec.conditions_of_lowering hi pk.region lower)⟩

theorem Generated.reviewed_general_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    {source target : SpecBlock} {compiler continuity : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler continuity
      sourceProbability probabilityCompiler targetProbability checks)
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de fuel c ctx.dim S)
    (hi : GuardErasedSpec.Inputs de fuel c ctx.dim source (SpecErrorEmission.compilerOption compiler)
      continuity ctx.D (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error ((g.draft.bounds env).junkAmp *
        ExactChannelBounds.factor (resetChain ctx.dim
          (pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ S actual : BaseCom ctx.dim,
        PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
        ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
          ctx.mb ctx.ma env saved = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c ctx.dim actual := by
  obtain ⟨S, actual, hs, ha, ht⟩ :=
    g.general_source env h de fuel c source _ continuity hs hi
  exact ⟨reviewed.sameClauses, reviewed.eight_obligations, S, actual, hs, ha,
    reviewed.transformation ▸ ht⟩

#verify_clean Generated.general_source
#verify_clean Generated.reviewed_general_source

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
