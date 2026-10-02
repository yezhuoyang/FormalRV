import FormalRV.QParamSpecPPM.ClosedProductionFrontend
import FormalRV.QParamSpecPPM.GuardedFullSpec

/-! Generated recursive certificates prove the actual saved quantum execution. Existing
source-spec transport supplies quantum and joint quantum/classical conclusions, including
inherited approximation. Construction alone never replaces the generated conditions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.execution (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    ∃ P S : BaseCom ctx.dim, ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      ∃ actual : BaseCom ctx.dim,
        ScopedGuardedPacket.Packet ctx.gs sf ctx.cfg ⟨.lit 0, []⟩ g.draft.after
          ctx.ae ctx.dim env 0 ctx.D ctx.M (g.draft.lo env) (g.draft.hi env)
          (g.draft.guards env) src g.target.out P S J
          (g.draft.bounds env).error (g.draft.bounds env).targetAmp
          (g.draft.bounds env).idealAmp (g.draft.bounds env).junkAmp ∧
        ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
          ctx.mb ctx.ma env saved = some actual ∧ ∀ ρ, c_eval actual ρ = c_eval P ρ := by
  obtain ⟨P, S, J, pk⟩ := g.draft.produced env h
  rw [g.output_eq] at pk
  obtain ⟨actual, ha, he⟩ := ClosedBranchInterpretation.realizes g.target.scoping pk.allocated
  refine ⟨P, S, J, actual, pk, ?_, he⟩
  simp [ClosedBranchInterpretation.denote, g.target.library, g.target.resolution, ha]

theorem Generated.correct (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) :
    Circ.toQParamPPMAST src = some g.compiled.raw ∧ ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧ ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
        actual S J (g.draft.bounds env).error := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  refine ⟨g.compiled.compilation, S, actual, pk.source.source, ha, J, ?_⟩
  intro ρ hρ
  rw [he]
  exact pk.region.lowering ρ hρ

theorem Generated.approximate_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have lower : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    SpecErrorResolved.spec_of_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J) (hs S pk.source.source)
      (GuardedSpecTransport.conditions_of_lowering hi pk.region lower)⟩

theorem Generated.full_source (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      ResolvedFullSpec.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp)
    (hc : GuardedFullSpec.Inputs de F sc source ctx.D) :
    ∃ S actual : BaseCom ctx.dim,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      ResolvedFullSpec.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨P, S, J, actual, pk, ha, he⟩ := g.execution env h
  have lower : ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      actual S J (g.draft.bounds env).error := by
    intro ρ hρ
    rw [he]
    exact pk.region.lowering ρ hρ
  exact ⟨S, actual, pk.source.source, ha,
    ResolvedFullSpec.spec_of_source de F sc ctx.dim source compiler continuity S actual
      (fun _ ↦ J) (hs S pk.source.source)
      (GuardedSpecTransport.conditions_of_lowering hi pk.region lower)
      (GuardedFullSpec.conditions pk.region de F sc source hc)⟩

#verify_clean Generated.execution
#verify_clean Generated.correct
#verify_clean Generated.approximate_source
#verify_clean Generated.full_source

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
