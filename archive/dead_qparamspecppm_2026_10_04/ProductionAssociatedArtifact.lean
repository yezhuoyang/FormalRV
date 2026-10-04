import FormalRV.QParamSpecPPM.ProductionArtifact

/-! Saved-artifact transport through a checked association of the actual scoped targets.
Both libraries and programs pass through synthesis and call scoping. The association checker
preserves operations, operands and retained records. Its allocator theorem then supplies the
channel equality; clients provide only the source proof and the generated resource checks. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.RegionComposition (pool)

structure SavedAssociation (ctx : Context) (expected : QParamPPMAST)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) where
  gadgets : PPMGadgetEnv
  resolved : QParamPPMAST
  out : QParamPPMAST
  width : GExpr
  library : Synthesis.resolveGadgets ctx.policy rawGs = some gadgets
  resolution : Synthesis.resolve ctx.policy saved = some resolved
  scoping : ScopedCalls.inlineCallsScoped gadgets ctx.tf resolved = some (out, width)
  shape : AllocatedAssociation.Shape expected out

def checkSavedAssociation (ctx : Context) (expected : QParamPPMAST)
    (rawGs : PPMGadgetEnv) (saved : QParamPPMAST) :
    Option (SavedAssociation ctx expected rawGs saved) := do
  match hg : Synthesis.resolveGadgets ctx.policy rawGs with
  | none => none
  | some gadgets =>
    match hr : Synthesis.resolve ctx.policy saved with
    | none => none
    | some resolved =>
      match ht : ScopedCalls.inlineCallsScoped gadgets ctx.tf resolved with
      | none => none
      | some (out, width) =>
        let shape ← AllocatedAssociation.relate expected out
        pure ⟨gadgets, resolved, out, width, hg, hr, ht, shape⟩

theorem SavedAssociation.denote {ctx : Context} {expected saved : QParamPPMAST}
    {rawGs : PPMGadgetEnv} (a : SavedAssociation ctx expected rawGs saved)
    {after : Cursor} {env : VarEnv} {C : BaseCom ctx.dim}
    (h : AllocatedAs ctx.cfg ⟨.lit 0, []⟩ after ctx.ae ctx.dim env expected C) :
    ∃ actual : BaseCom ctx.dim,
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim
        ctx.ab ctx.mb ctx.ma env saved = some actual ∧
      ∀ ρ, c_eval actual ρ = c_eval C ρ :=
  (ScopedInterpretation.Realizes.of_allocated a.resolution a.scoping
    (a.shape.allocated h)).denote a.library

theorem approxSpecTriple_congr {b : SpecBlock} {de : DefEnv} {F : Nat} {sc : Ctx}
    {dim : Nat} {A B : BaseCom dim} (he : ∀ ρ, c_eval A ρ = c_eval B ρ)
    (h : SpecErrorResolved.approxSpecTriple b de F sc dim A) :
    SpecErrorResolved.approxSpecTriple b de F sc dim B := by
  unfold SpecErrorResolved.approxSpecTriple at h ⊢
  simpa only [funext he] using h

variable {ctx : Context} {sf : Nat} {src : Circ}

theorem Generated.associated_execution
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (a : SavedAssociation ctx g.stage.out savedGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ original actual : BaseCom ctx.dim,
      ScopedInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env g.stage.raw = some original ∧
      ScopedInterpretation.denote ctx.policy savedGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ∀ ρ, c_eval original ρ = c_eval actual ρ := by
  obtain ⟨P, S, J, pk⟩ := ScopedPacketProducer.produce (g.checked env h)
  obtain ⟨original, ho, heo⟩ :=
    (ScopedInterpretation.Realizes.of_allocated g.stage.resolution (g.stage.pins rawGs hl).scoping
      pk.allocated).denote hl
  obtain ⟨actual, ha, hea⟩ := a.denote pk.allocated
  exact ⟨original, actual, ho, ha, fun ρ ↦ (heo ρ).trans (hea ρ).symm⟩

theorem Generated.correct_associated_artifact
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (a : SavedAssociation ctx g.stage.out savedGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ScopedInterpretation.denote ctx.policy savedGs ctx.tf ctx.ae ctx.dim ctx.ab ctx.mb ctx.ma
        env saved = some actual ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨_, S, original, hs, ho, J, hj⟩ := g.correct rawGs hl env h
  obtain ⟨other, actual, ho', ha, he⟩ := g.associated_execution rawGs savedGs saved hl a env h
  have heq : original = other := Option.some.inj (ho.symm.trans ho')
  subst other
  refine ⟨S, actual, hs, ha, J, ?_⟩
  unfold ApproxLowersUpToJunkOn at hj ⊢
  simpa only [funext he] using hj

theorem Generated.exact_source_associated_artifact
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (a : SavedAssociation ctx g.stage.out savedGs saved)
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
  obtain ⟨_, S, original, hs, ho, hspec⟩ :=
    g.exact_source rawGs hl env h de F sc source compiler continuity hs hi
  obtain ⟨other, actual, ho', ha, he⟩ := g.associated_execution rawGs savedGs saved hl a env h
  have heq : original = other := Option.some.inj (ho.symm.trans ho')
  subst other
  exact ⟨S, actual, hs, ha, approxSpecTriple_congr he hspec⟩

theorem Generated.approximate_source_associated_artifact
    (g : Generated ctx sf ⟨.lit 0, []⟩ (.lit 0) src) (rawGs savedGs : PPMGadgetEnv)
    (saved : QParamPPMAST) (hl : Synthesis.resolveGadgets ctx.policy rawGs = some ctx.pgs)
    (a : SavedAssociation ctx g.stage.out savedGs saved)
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
  obtain ⟨_, S, original, hs, ho, hspec⟩ :=
    g.approximate_source rawGs hl env h de F sc source compiler continuity hs hi
  obtain ⟨other, actual, ho', ha, he⟩ := g.associated_execution rawGs savedGs saved hl a env h
  have heq : original = other := Option.some.inj (ho.symm.trans ho')
  subst other
  exact ⟨S, actual, hs, ha, approxSpecTriple_congr he hspec⟩

#verify_clean checkSavedAssociation
#verify_clean SavedAssociation.denote
#verify_clean approxSpecTriple_congr
#verify_clean Generated.associated_execution
#verify_clean Generated.correct_associated_artifact
#verify_clean Generated.exact_source_associated_artifact
#verify_clean Generated.approximate_source_associated_artifact

end FormalRV.QParamSpecPPM.ProductionFrontend
