import FormalRV.QParamSpecPPM.ClosedProductionSemantics
import FormalRV.QParamSpecPPM.GuardedOutcomeTransport

/-! Joint quantum/outcome transport from source proofs through an automatically generated
guarded compilation proof. All source record checks inspect the canonical source command. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedProductionCore (sourceCommand source_eq)
open FormalRV.QParamSpecPPM.ClassicalExecution FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped Matrix.Norms.L2Operator

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.retained_error (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (data : List Nat)
    (hd : ∀ w ∈ data, w < ctx.D)
    (hsafe : ∀ r ∈ g.draft.guards env, Safe r
      (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 src)) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ∀ ρ, CleanOn ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env)) ρ →
        ClassicalOn ctx.dim (g.draft.guards env) ρ →
        ‖forgetRest ctx.dim (restWires ctx.dim data) (c_eval actual ρ) -
          forgetRest ctx.dim (restWires ctx.dim data) (c_eval S ρ)‖ ≤
        (ExactChannelBounds.factor (resetChain ctx.dim (restWires ctx.dim data)) *
          (g.draft.bounds env).error) * ‖ρ‖ := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  rw [source_eq pk.source] at hsafe
  refine ⟨S, actual, pk.source.source, ha, ?_⟩
  intro ρ hρ hc
  rw [he]
  exact ClassicalExecution.retained_error pk.region hd hsafe ρ hρ hc

theorem Generated.semantic_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (quantum probability inherited : Option SExpr) (continuity : SExpr)
    (hq : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hp : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      approxSpecOutcomesOf source inherited de F sc ctx.dim S)
    (hiq : GuardedSpecTransport.Inputs de F sc ctx.dim source quantum continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp)
    (hip : GuardedOutcomeTransport.Inputs de F sc ctx.dim source probability inherited ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.guards env)
      (g.draft.bounds env).error)
    (hsafe : ∀ r ∈ g.draft.guards env, Safe r
      (sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 src)) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block quantum continuity source)
        de F sc ctx.dim actual ∧
      approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
        (SpecErrorEmission.combine probability (.lit 1) inherited) de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  rw [source_eq pk.source] at hsafe
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_source de F sc ctx.dim source quantum continuity S actual
      (fun _ ↦ J) (hq S pk.source.source)
      (GuardedSpecTransport.conditions_of_lowering hiq pk.region hl),
    GuardedOutcomeTransport.approximate_source pk.region hl de F sc source probability inherited
      quantum continuity (hp S pk.source.source) hip hsafe⟩

#verify_clean Generated.retained_error
#verify_clean Generated.semantic_source

end FormalRV.QParamSpecPPM.ClosedProductionFrontend

