import FormalRV.QParamSpecPPM.CitedBackwardDraft
import FormalRV.QParamSpecPPM.PrimitiveRunBackward

/-! Offset-aware local run admission for retained descending callers. The existing compact
run theorem supplies preservation of past records at the actual placement. Scope equations
remain explicit syntactic witnesses; no semantic preservation premise is requested. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedBackwardDraft

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (ancStart recordStart)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedProductionCore (source_eq)

noncomputable def runAt (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names)) :
    Draft ctx sf tf s0 r0 off src target where
  after := s1
  records := (ProductionDraft.run ctx sf r0 off site src).after
  lo := (ProductionDraft.run ctx sf r0 off site src).lo
  hi := (ProductionDraft.run ctx sf r0 off site src).hi
  bounds _ := ScopedProductionCore.Bounds.exact
  conditions env := (ProductionDraft.run ctx sf r0 off site src).conditions env ∧
    ancStart (ctx.cfgAt off) env ctx.ae site + preparationCount (merged src) ≤
      ctx.mb.eval env ctx.ae ∧
    ctx.mb.eval env ctx.ae ≤ recordStart (ctx.cfgAt off) r0 env ctx.ae
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨⟨hf, hc, hb, hda, _, hrm, hm, hdim⟩, har, hr⟩ := h
    obtain ⟨S, _, _, pk⟩ := PrimitiveRunBackward.packet ctx.gs sf ctx.pgs
      ((merged src).length + 16) (ctx.cfgAt off) r0 env ctx.ae ctx.dim ctx.D
      (ctx.mb.eval env ctx.ae) site (.lit 0) [] src hf le_rfl hc hb hda har hr
      (by simpa only [Context.cfgAt, hm] using hrm)
      (by simpa only [Context.cfgAt, hm] using hdim)
    refine ⟨_, S, ScopedCheckedRun.junk (ctx.cfgAt off) r0 env ctx.ae ctx.dim site src,
      pk.source, .region closed scope pk.allocated, ?_⟩
    simpa only [ProductionDraft.run, ScopedProductionCore.Bounds.exact,
      Context.cfgAt, hm] using pk.region

#verify_clean runAt

end FormalRV.QParamSpecPPM.CitedBackwardDraft
