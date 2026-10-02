import FormalRV.QParamSpecPPM.ClosedProductionRecordAdmission
import FormalRV.QParamSpecPPM.AccessHandleSupport

/-! Source-spec transport and definite assignment for the same actual target. Quantum
approximation is inherited unchanged from the existing compiler theorem. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ProductionDraft ContextualAllocation RegionComposition Junk

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem Generated.correct_with_access (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb)
    (ha : AccessSummary.Verified g.target.out env ctx.ae) :
    ∃ S actual : BaseCom ctx.dim, ∃ c : Circ,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c ∧
      c.toBaseCom ctx.ae ctx.dim env 0 = some actual ∧
      (CircuitRecordSSA.writes env ctx.ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes env ctx.ae c, r < ctx.M) ∧
      (∀ choose, AccessSummary.Safe [] (AccessSummary.trace choose env ctx.ae g.target.out)) ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨S, actual, c, hs, hd, hc, hb, hssa, hcap, hq⟩ :=
    g.correct_with_records env h cb hr
  exact ⟨S, actual, c, hs, hd, hc, hb, hssa, hcap, ha.read_before_write, hq⟩

theorem Generated.approximate_source_with_access (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (cb : Nat) (hr : RecordInputs g env cb)
    (ha : AccessSummary.Verified g.target.out env ctx.ae)
    (de : DefEnv) (F : Nat) (sc : Ctx) (source : SpecBlock)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : ∀ S : BaseCom ctx.dim, PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S →
      SpecErrorResolved.approxSpecTriple source de F sc ctx.dim S)
    (hi : GuardedSpecTransport.Inputs de F sc ctx.dim source compiler continuity ctx.D
      (g.draft.guards env) (pool ctx.M (g.draft.lo env) (g.draft.hi env))
      (g.draft.bounds env).error (g.draft.bounds env).junkAmp) :
    ∃ S actual : BaseCom ctx.dim, ∃ c : Circ,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c ∧
      c.toBaseCom ctx.ae ctx.dim env 0 = some actual ∧
      (CircuitRecordSSA.writes env ctx.ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes env ctx.ae c, r < ctx.M) ∧
      (∀ choose, AccessSummary.Safe [] (AccessSummary.trace choose env ctx.ae g.target.out)) ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨S, actual, c, hsrc, hd, hc, hb, hssa, hcap, hspec⟩ :=
    g.approximate_source_with_records env h cb hr de F sc source compiler continuity hs hi
  exact ⟨S, actual, c, hsrc, hd, hc, hb, hssa, hcap, ha.read_before_write, hspec⟩

#verify_clean Generated.correct_with_access
#verify_clean Generated.approximate_source_with_access

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
