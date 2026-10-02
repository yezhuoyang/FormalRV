import FormalRV.QParamSpecPPM.ProductionFrontendSpec

/-! One saved-artifact endpoint for every generated admission. The comparison runs the real
synthesis, call scoper and record allocator on both artifacts. It compares all allocated
instructions and retained record addresses, without assuming target semantic equivalence.
The generated certificate proves successful execution, so two failed allocations cannot
establish a specification through this interface. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

def allocation (ctx : Context) (rawGs : PPMGadgetEnv) (p : QParamPPMAST) : Option Circ := do
  let gs ← Synthesis.resolveGadgets ctx.policy rawGs
  let resolved ← Synthesis.resolve ctx.policy p
  let (out, _) ← ScopedCalls.inlineCallsScoped gs ctx.tf resolved
  toCircFresh ctx.ab ctx.mb ctx.ma out

theorem denote_allocation (ctx : Context) (rawGs : PPMGadgetEnv) (env : VarEnv)
    (p : QParamPPMAST) :
    ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
      env p = (allocation ctx rawGs p).bind (fun c ↦ c.toBaseCom ctx.ae ctx.dim env 0) := by
  simp only [ScopedInterpretation.denote, allocation, bind, Option.bind_assoc]

theorem denote_eq_of_allocation (ctx : Context) (gs₁ gs₂ : PPMGadgetEnv)
    (p₁ p₂ : QParamPPMAST) (h : allocation ctx gs₁ p₁ = allocation ctx gs₂ p₂)
    (env : VarEnv) :
    ScopedInterpretation.denote ctx.policy gs₁ ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
      env p₁ =
    ScopedInterpretation.denote ctx.policy gs₂ ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
      env p₂ := by
  rw [denote_allocation, denote_allocation, h]

variable {ctx : Context} {sf : Nat} {src : Circ}

theorem Generated.correct_artifact
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (ha : allocation ctx rawGs g.stage.raw = allocation ctx savedGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy savedGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨_, S, actual, hS, hactual, J, hJ⟩ := g.correct rawGs hl env h
  rw [denote_eq_of_allocation ctx rawGs savedGs g.stage.raw saved ha env] at hactual
  exact ⟨S, actual, hS, hactual, J, hJ⟩

theorem Generated.exact_source_artifact
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (ha : allocation ctx rawGs g.stage.raw = allocation ctx savedGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      specTriple source de F sc ctx.dim S)
    (hi : ScopedExactSpecTransport.Inputs de F sc ctx.dim source compiler ctx.D
      (pool ctx.M (g.draft.lo env) (g.draft.hi env)) (g.draft.bounds env).error) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy savedGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨_, S, actual, hS, hactual, hspec⟩ :=
    g.exact_source rawGs hl env h de F sc source compiler continuity hs hi
  rw [denote_eq_of_allocation ctx rawGs savedGs g.stage.raw saved ha env] at hactual
  exact ⟨S, actual, hS, hactual, hspec⟩

theorem Generated.approximate_source_artifact
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (ha : allocation ctx rawGs g.stage.raw = allocation ctx savedGs saved)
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
      ScopedInterpretation.denote ctx.policy savedGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨_, S, actual, hS, hactual, hspec⟩ :=
    g.approximate_source rawGs hl env h de F sc source compiler continuity hs hi
  rw [denote_eq_of_allocation ctx rawGs savedGs g.stage.raw saved ha env] at hactual
  exact ⟨S, actual, hS, hactual, hspec⟩

#verify_clean denote_allocation
#verify_clean denote_eq_of_allocation
#verify_clean Generated.correct_artifact
#verify_clean Generated.exact_source_artifact
#verify_clean Generated.approximate_source_artifact

end FormalRV.QParamSpecPPM.ProductionFrontend
