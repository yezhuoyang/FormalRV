import FormalRV.QParamSpecPPM.Production.ProductionFrontend

/-!
# Generated obligations and source-specification transport

This module connects the generated obligation interface to source-specification transport:
`Generated.correct`, `Generated.exact_source` and `Generated.approximate_source`. Only source correctness,
the generated conditions and explicit specification budgets remain client premises. Target semantic
composition is assembled by the frontend and the shared producer.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

variable {ctx : Context} {sf : Nat} {src : Circ}

theorem Generated.correct
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs : PPMGadgetEnv)
    (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.stage.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.stage.raw = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error :=

  ScopedProducedSpec.correct (g.checked env h) (g.stage.pins rawGs hl)

theorem Generated.exact_source
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs : PPMGadgetEnv)
    (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de F sc ctx.dim S)
    (hi : ScopedExactSpecTransport.Inputs de F sc ctx.dim source compiler ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    Circ.toQParamPPMAST src = some g.stage.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.stage.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual :=

  ScopedProducedSpec.exact_source de F sc source compiler continuity
    (g.checked env h) (g.stage.pins rawGs hl) hs hi

theorem Generated.approximate_source
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs : PPMGadgetEnv)
    (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : ScopedApproximateSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error
      ((g.draft.bounds env).junkAmp * ExactChannelBounds.factor
        (resetChain ctx.dim (pool ctx.M (g.draft.lo env) (g.draft.hi env))))) :
    Circ.toQParamPPMAST src = some g.stage.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.stage.raw = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual :=

  ScopedProducedSpec.approximate_source de F sc source compiler continuity
    (g.checked env h) (g.stage.pins rawGs hl) hs hi

#verify_clean Generated.correct
#verify_clean Generated.exact_source
#verify_clean Generated.approximate_source

end FormalRV.QParamSpecPPM.ProductionFrontend
