import FormalRV.QParamSpecPPM.ClosedProductionAccessAdmission
import FormalRV.QParamSpecPPM.AccessCapacity

/-! One compiler endpoint joins source semantics, emitted specification error, interpreter
record admission and zero-origin VM admission for the same actual target. The VM hypotheses
are existing structural address/access/width checks, not quantum correctness assumptions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedProductionFrontend

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ProductionDraft ContextualAllocation RegionComposition Junk

def VMExecution (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (capacity : SSAReservation.Register → Nat) : Prop :=
  ∀ choose, AccessSummary.Safe [] (AccessSummary.trace choose env ae p) ∧
    (∀ r, (AccessCapacity.creations r (AccessSummary.trace choose env ae p)).Nodup) ∧
    ∀ event ∈ AccessSummary.trace choose env ae p,
      (AccessCapacity.handleOf event).2 < capacity (AccessCapacity.handleOf event).1

variable {ctx : Context} {sf : Nat} {src : Circ} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}

theorem RecordInputs.of_output (g : Generated ctx sf src rawGs saved)
    (p : QParamPPMAST) (he : g.target.out = p) (env : VarEnv) (cb : Nat)
    (hl : AllocatorRecordLayout.check (.add ctx.mb (.lit 0)) p = true)
    (hs : SSAReservation.conditions .c env ctx.ae cb p)
    (hp : cb + (SSAReservation.width .c p).eval env ctx.ae ≤ ctx.mb.eval env ctx.ae)
    (hm : ctx.mb.eval env ctx.ae + (mWidth p).eval env ctx.ae ≤ ctx.M) :
    RecordInputs g env cb := by
  subst p
  exact ⟨hl, hs, hp, hm⟩

theorem Generated.correct_with_vm (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (hr : RecordInputs g env 0)
    (capacity : SSAReservation.Register → Nat)
    (hv : AccessCapacity.Admitted g.target.out env ctx.ae capacity) :
    ∃ S actual : BaseCom ctx.dim, ∃ c : Circ,
      PendingCompiler.SourceAt ctx.gs sf ctx.ae ctx.dim env 0 src S ∧
      ClosedBranchInterpretation.denote ctx.policy rawGs ctx.tf ctx.ae ctx.dim ctx.ab
        ctx.mb ctx.ma env saved = some actual ∧
      toCircFresh ctx.ab ctx.mb ctx.ma g.target.out = some c ∧
      c.toBaseCom ctx.ae ctx.dim env 0 = some actual ∧
      (CircuitRecordSSA.writes env ctx.ae c).Nodup ∧
      (∀ r ∈ CircuitRecordSSA.writes env ctx.ae c, r < ctx.M) ∧
      VMExecution g.target.out env ctx.ae capacity ∧
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        ApproxLowersUpToJunkOn (pool ctx.M (g.draft.lo env) (g.draft.hi env))
          actual S J (g.draft.bounds env).error := by
  obtain ⟨S, actual, c, hs, hd, hc, hb, hssa, hcap, hq⟩ :=
    g.correct_with_records env h 0 hr
  exact ⟨S, actual, c, hs, hd, hc, hb, hssa, hcap, hv.execution, hq⟩

theorem Generated.approximate_source_with_vm (g : Generated ctx sf src rawGs saved)
    (env : VarEnv) (h : g.draft.conditions env) (hr : RecordInputs g env 0)
    (capacity : SSAReservation.Register → Nat)
    (hv : AccessCapacity.Admitted g.target.out env ctx.ae capacity)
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
      VMExecution g.target.out env ctx.ae capacity ∧
      SpecErrorResolved.approxSpecTriple (SpecErrorEmission.block compiler continuity source)
        de F sc ctx.dim actual := by
  obtain ⟨S, actual, c, hs, hd, hc, hb, hssa, hcap, hspec⟩ :=
    g.approximate_source_with_records env h 0 hr de F sc source compiler continuity hs hi
  exact ⟨S, actual, c, hs, hd, hc, hb, hssa, hcap, hv.execution, hspec⟩

#verify_clean Generated.correct_with_vm
#verify_clean RecordInputs.of_output
#verify_clean Generated.approximate_source_with_vm

end FormalRV.QParamSpecPPM.ClosedProductionFrontend
