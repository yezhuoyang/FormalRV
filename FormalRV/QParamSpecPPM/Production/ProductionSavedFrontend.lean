import FormalRV.QParamSpecPPM.Production.ProductionFrontendSpec

/-!
# Structural proof generation against a saved program

This module generates the same structural proof against an actual saved program. The source compiler
still runs; the saved synthesis and scoping result (`Stage`, `stage`) guides the draft builder in
`build`. Every changed leaf must satisfy an implemented lowering rule and every enclosing allocation must
pass its generated check. No saved-channel equality or target specification is assumed. The results are
`Generated.execution`, `Generated.correct`, `Generated.exact_source` and `Generated.approximate_source`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionSavedFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

structure Stage (ctx : Context) (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) where
  gadgets : PPMGadgetEnv
  resolved : QParamPPMAST
  out : QParamPPMAST
  width : GExpr
  library : Synthesis.resolveGadgets ctx.policy rawGs = some gadgets
  resolution : Synthesis.resolve ctx.policy saved = some resolved
  scoping : ScopedCalls.inlineCallsScoped gadgets ctx.tf resolved = some (out, width)

def stage (ctx : Context) (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) :
    Option (Stage ctx rawGs saved) :=
  match hg : Synthesis.resolveGadgets ctx.policy rawGs with
  | none => none
  | some gadgets =>
    match hr : Synthesis.resolve ctx.policy saved with
    | none => none
    | some resolved =>
      match ht : ScopedCalls.inlineCallsScoped gadgets ctx.tf resolved with
      | none => none
      | some (out, width) => some ⟨gadgets, resolved, out, width, hg, hr, ht⟩

structure Generated (ctx : Context) (sf : Nat) (src : Circ)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) where
  compiled : ProductionCompile.At ctx (.lit 0) src
  target : Stage ctx rawGs saved
  draft : Draft ctx sf ⟨.lit 0, []⟩ (.lit 0) src
  output_eq : draft.out = target.out
  next_eq : draft.next = target.width

noncomputable def build (ctx : Context) (sf : Nat) (src : Circ)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) :
    Option (Generated ctx sf src rawGs saved) := do
  let compiled ← ProductionCompile.compileAt ctx (.lit 0) src
  let target ← stage ctx rawGs saved
  let d ← ProductionFrontend.buildDraft ctx sf ⟨.lit 0, []⟩ (.lit 0) (.lit 0) src
    (some (target.out, target.width))
  match hd : ProductionFrontend.finishDraft target.out target.width d with
  | none => none
  | some result => some ⟨compiled, target, result,
      (ProductionFrontend.finishDraft_out hd).1, (ProductionFrontend.finishDraft_out hd).2⟩

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.execution (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ P S : BaseCom ctx.dim, ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      ∃ actual : BaseCom ctx.dim,
        ScopedProgramComposition.Packet ctx.gs sf ctx.cfg ⟨.lit 0, []⟩ g.draft.after
          ctx.ae ctx.dim env 0 ctx.D ctx.M (g.draft.lo env) (g.draft.hi env)
          src g.target.out P S J (g.draft.bounds env).error (g.draft.bounds env).targetAmp
          (g.draft.bounds env).idealAmp (g.draft.bounds env).junkAmp ∧
        ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
          env saved = some actual ∧
        ∀ ρ, c_eval actual ρ = c_eval P ρ := by
  have hc := g.draft.checked env h
  rw [g.output_eq] at hc
  obtain ⟨P, S, J, pk⟩ := ScopedPacketProducer.produce hc
  obtain ⟨actual, ha, he⟩ :=
    (ScopedInterpretation.Realizes.of_allocated g.target.resolution g.target.scoping
      pk.allocated).denote g.target.library
  exact ⟨P, S, J, actual, pk, ha, he⟩

theorem Generated.correct (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  refine ⟨g.compiled.compilation, S, actual, pk.source.source, ha, J, ?_⟩
  intro ρ hρ
  rw [he]
  exact pk.region.lowering ρ hρ

theorem Generated.exact_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de F sc ctx.dim S)
    (hi : ScopedExactSpecTransport.Inputs de F sc ctx.dim source compiler ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_exact_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J) (hs S pk.source.source)
      (ScopedExactSpecTransport.conditions_of_lowering hi pk.region hl)⟩

theorem Generated.approximate_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : ScopedApproximateSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      ((g.draft.bounds env).junkAmp * ExactChannelBounds.factor
        (resetChain ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have hl : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J ∘ forgetRest ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env)))
      (hs S pk.source.source)
      (ScopedApproximateSpecTransport.conditions_of_lowering hi pk.region hl)⟩

#verify_clean stage
#verify_clean build
#verify_clean Generated.execution
#verify_clean Generated.correct
#verify_clean Generated.exact_source
#verify_clean Generated.approximate_source

end FormalRV.QParamSpecPPM.ProductionSavedFrontend
