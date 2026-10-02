import FormalRV.QParamSpecPPM.ClosedProductionGeneralSpec
import FormalRV.QParamSpecPPM.ExactSourceSpec

/-! The generated compiler certificate and an exact source specification suffice without
an inherited-error amplification calculation. Compiler approximation is still bounded and
the source's zero-error premise is explicit; actual saved rows can use the reviewed endpoint.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.RegionComposition (pool)

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.exact_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock) (compiler : Option SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de fuel c ctx.dim S)
    (hi : ExactSourceSpec.Inputs de fuel c ctx.dim source compiler ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler (.lit 1) source)
        de fuel c ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have lower : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    ExactSourceSpec.spec_of_lowering pk.region lower de fuel c source compiler
      (hs S pk.source.source) hi⟩

theorem Generated.reviewed_exact_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    {source target : SpecBlock} {compiler : SExpr}
    {sourceProbability probabilityCompiler targetProbability : Option SExpr}
    {checks : List CompilationChecks.Check}
    (reviewed : SpecErrorReflection.Reviewed source target compiler (.lit 1)
      sourceProbability probabilityCompiler targetProbability checks)
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de fuel c ctx.dim S)
    (hi : ExactSourceSpec.Inputs de fuel c ctx.dim source (SpecErrorEmission.compilerOption compiler)
      ctx.D (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error) :
    ApproximateSpec.SameClauses source target ∧
      (∀ check : CompilationChecks.Check, check ∈ checks) ∧
      ∃ S actual : BaseCom ctx.dim,
        PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
        ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
          ctx.mb ctx.ma env saved = some actual ∧
        SpecErrorResolved.approxSpecTriple target de fuel c ctx.dim actual := by
  obtain ⟨S, actual, hs, ha, ht⟩ := g.exact_source env h de fuel c source _ hs hi
  exact ⟨reviewed.sameClauses, reviewed.eight_obligations, S, actual, hs, ha,
    reviewed.transformation ▸ ht⟩

theorem Generated.spatial_exact_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock) (compiler : Option SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de fuel c ctx.dim S)
    (hi : ExactSourceSpec.SpatialInputs de fuel c source compiler ctx.D
      (g.draft.guards env) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler (.lit 1) source)
        de fuel c ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  exact g.exact_source env h de fuel c source compiler hs
    (ExactSourceSpec.inputs_of_spatial pk.region.record_after pk.region.ordered
      pk.region.record_before pk.region.syndrome_lt hi)

/-- Direct interface for an already proved exact QParam quantum column. The shared
zero-error bridge supplies the approximate interface once for every generated program. -/
theorem Generated.spatial_original_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (source : SpecBlock) (compiler : Option SExpr)
    (hno : ∀ post, source.ensures = some post → post.err = none)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de fuel c ctx.dim S)
    (hi : ExactSourceSpec.SpatialInputs de fuel c source compiler ctx.D
      (g.draft.guards env) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler (.lit 1) source)
        de fuel c ctx.dim actual := by
  apply g.spatial_exact_source env h de fuel c source compiler _ hi
  intro S hS
  exact SpecErrorResolved.spec_of_old
    ((ApproximateSpec.approxSpecTriple_no_error_iff source de fuel c ctx.dim S hno).mpr
      (hs S hS))

#verify_clean Generated.exact_source
#verify_clean Generated.reviewed_exact_source
#verify_clean Generated.spatial_exact_source
#verify_clean Generated.spatial_original_source

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
