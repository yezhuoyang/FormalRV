import FormalRV.QParamSpecPPM.GuardedProductionDraft
import FormalRV.QParamSpecPPM.DescendingBounds

/-! Connect the existing checked backward run producer to automatic guarded drafts. Its
conditions are syntax checks and scalar bounds, including the common record floor. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (recordStart)
open FormalRV.QParamSpecPPM.ScopedCheckedRunLoops
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target)
open FormalRV.QParam (depth)

noncomputable def descendingRun (ctx : Context) (sf : Nat) (st : Cursor)
    (v : String) (hi site : GExpr) (body : Circ) (out : QParamPPMAST) (next : GExpr) :
    Draft ctx (sf+1) st (.forRangeDown v hi body) where
  out := .forRangeDown v hi out
  after := ScopedCheckedRunLoops.finish st v hi out
  next := next
  lo env := recordStart ctx.cfg st env ctx.ae
  hi env := recordStart ctx.cfg st env ctx.ae +
    (recordPitch v hi (mWidth out)).eval env ctx.ae * hi.eval env ctx.ae
  bounds env := Bounds.down (fun k ↦
    ⟨0, ExactChannelBounds.factor (physical ctx.cfg st ctx.ae env ctx.dim v hi site body out k),
      resourceAmp ctx.cfg st ctx.ae env ctx.dim v hi site body out k *
        ExactChannelBounds.factor (ideal ctx.gs sf ctx.ae ctx.dim ((v, k) :: env) 0 body),
      resourceAmp ctx.cfg st ctx.ae env ctx.dim v hi site body out k⟩) (hi.eval env ctx.ae)
  guards _ := []
  conditions env := depth body ≤ sf ∧ (merged body).length + 16 ≤ ctx.tf ∧
    ScopedCheckedRunLoops.Bounds ctx.cfg st ctx.ae env ctx.dim 0 ctx.D
      (ctx.mb.eval env ctx.ae) ctx.M (recordStart ctx.cfg st env ctx.ae)
      ((recordPitch v hi (mWidth out)).eval env ctx.ae) v hi site body out
  isExact := true
  error_zero _ _ := Bounds.down_error_zero _ _ (fun _ ↦ rfl)
  produced env h := by
    have pk := ScopedCheckedRunLoops.forRangeDown ctx.gs sf ctx.pgs ctx.tf ctx.cfg st ctx.ae env
      ctx.dim 0 ctx.D (ctx.mb.eval env ctx.ae) ctx.M (recordStart ctx.cfg st env ctx.ae)
      ((recordPitch v hi (mWidth out)).eval env ctx.ae) v hi site body out h.1 h.2.1 h.2.2
    refine ⟨_, _, Junk.junkFoldL (resourceMap ctx.cfg st ctx.ae env ctx.dim v hi site body out)
      (List.range (hi.eval env ctx.ae)).reverse id, pk.source, pk.allocated, ?_⟩
    simpa only [Bounds.down, ScopedCheckedRunLoops.zero_error] using
      GuardedRegionComposition.of_plain pk.region.toCapsule

/-- Only the existing run syntax or its checked renderer normalization selects this rule.
An approximate target that deletes a rotation must use a different proof rule. -/
noncomputable def descendingRun? (ctx : Context) (sf : Nat) (st : Cursor)
    (v : String) (hi site : GExpr) (body : Circ) (out : QParamPPMAST) (next : GExpr) :
    Option (Draft ctx (sf+1) st (.forRangeDown v hi body)) :=
  if ProductionFrontend.coherent body && ScopedCheckedRunIntervals.backendCheck body &&
      (out == target site body || out == DJTransport.normApp (target site body)) then
    some (descendingRun ctx sf st v hi site body out next)
  else none

#verify_clean descendingRun
#verify_clean descendingRun?

end FormalRV.QParamSpecPPM.GuardedProductionDraft
