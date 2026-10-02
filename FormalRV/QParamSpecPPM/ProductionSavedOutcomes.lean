import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.ScopedOutcomeTransport

/-! Generated compilation and proved source specs establish the quantum and outcome columns
of one actual saved execution. The emitted quantum tolerance includes continuity times source
error; the emitted probability tolerance adds the source probability error once. Resource and
classical-support columns remain separate: this theorem does not label them proved. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionSavedFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.RegionComposition (pool)

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.approximate_outcomes (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler inherited quantum : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      approxSpecOutcomesOf source inherited de F sc ctx.dim S)
    (hi : ScopedOutcomeTransport.Inputs de F sc ctx.dim source compiler inherited ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
        (SpecErrorEmission.combine compiler (.lit 1) inherited) de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    ScopedOutcomeTransport.approximate_source pk.region hl de F sc source compiler inherited
      quantum continuity (hs S pk.source.source) hi⟩

theorem Generated.exact_outcomes (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler quantum : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specOutcomesOf source de F sc ctx.dim S)
    (hi : ScopedOutcomeTransport.Inputs de F sc ctx.dim source compiler none ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
        compiler de F sc ctx.dim actual := by
  have result := g.approximate_outcomes env h de F sc source compiler none quantum continuity
    (fun S hS ↦ (approxSpecOutcomesOf_none ..).mpr (hs S hS)) hi
  cases compiler <;> exact result

/-- The common exact-source entry point proves both emitted columns with one invocation. -/
theorem Generated.semantic_exact_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (quantum probability : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de F sc ctx.dim S)
    (ho : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specOutcomesOf source de F sc ctx.dim S)
    (hi : ScopedExactSpecTransport.Inputs de F sc ctx.dim source quantum ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error)
    (hp : ScopedOutcomeTransport.Inputs de F sc ctx.dim source probability none ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block quantum continuity source)
        de F sc ctx.dim actual ∧
      approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
        probability de F sc ctx.dim actual := by
  obtain ⟨S, actual, hS, ha, hq⟩ :=
    g.exact_source env h de F sc source quantum continuity hs hi
  obtain ⟨_, other, _, hb, hout⟩ :=
    g.exact_outcomes env h de F sc source probability quantum continuity ho hp
  have he : other = actual := Option.some.inj (hb.symm.trans ha)
  exact ⟨S, actual, hS, ha, hq, he ▸ hout⟩

/-- Both columns concern the same saved channel. All program-specific semantic premises are
source proofs; compilation and frame/readout transparency are supplied by the producer. -/
theorem Generated.semantic_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (quantum probability inheritedProbability : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (ho : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      approxSpecOutcomesOf source inheritedProbability de F sc ctx.dim S)
    (hi : ScopedApproximateSpecTransport.Inputs de F sc ctx.dim source quantum continuity ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      ((g.draft.bounds env).junkAmp * ExactChannelBounds.factor
        (resetChain ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env)))))
    (hp : ScopedOutcomeTransport.Inputs de F sc ctx.dim source probability inheritedProbability
      ctx.D (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block quantum continuity source)
        de F sc ctx.dim actual ∧
      approxSpecOutcomesOf (SpecErrorEmission.block quantum continuity source)
        (SpecErrorEmission.combine probability (.lit 1) inheritedProbability)
        de F sc ctx.dim actual := by
  obtain ⟨S, actual, hS, ha, hq⟩ :=
    g.approximate_source env h de F sc source quantum continuity hs hi
  obtain ⟨_, other, _, hb, hout⟩ :=
    g.approximate_outcomes env h de F sc source probability inheritedProbability
      quantum continuity ho hp
  have he : other = actual := Option.some.inj (hb.symm.trans ha)
  exact ⟨S, actual, hS, ha, hq, he ▸ hout⟩

#verify_clean FormalRV.QParamSpecPPM.ProductionSavedFrontend.Generated.approximate_outcomes
#verify_clean FormalRV.QParamSpecPPM.ProductionSavedFrontend.Generated.exact_outcomes
#verify_clean FormalRV.QParamSpecPPM.ProductionSavedFrontend.Generated.semantic_exact_source
#verify_clean FormalRV.QParamSpecPPM.ProductionSavedFrontend.Generated.semantic_source

end FormalRV.QParamSpecPPM.ProductionSavedFrontend
