import FormalRV.QParamSpecPPM.SavedResourceCertificate
import FormalRV.QParamSpecPPM.AccessCapacity

/-! Capacity admission uses the same actual saved stage and generated resource expressions.
The VM reservation must fit the available dimension; a count equality alone is insufficient.
The physical layout remains the existing `ResourceColumn.Layout`. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ProductionSavedFrontend

open FormalRV.QParamPPM FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang (GExpr VarEnv)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

theorem Stage.capacity_admission {ctx : Context} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (s : Stage ctx rawGs saved) (dataEnd : GExpr) (compiler : SExpr)
    (column : AuthoredResourceColumn.Column)
    (emitted : GeneratedResourceColumn.emit s.out s.width dataEnd compiler = .ok column)
    (de : DefEnv) (fuel : Nat) (env : VarEnv) (sc : Ctx)
    (hc : GeneratedResourceColumn.Inputs env ctx.ae sc s.out s.width dataEnd)
    (hfit : toN (SExpr.evalF de fuel sc column.embedding) ≤ ctx.dim)
    (ha : ctx.ab.eval env ctx.ae = dataEnd.eval env ctx.ae)
    (hr : ctx.mb.eval env ctx.ae = dataEnd.eval env ctx.ae + s.width.eval env ctx.ae)
    (hp : ctx.ma.eval env ctx.ae = dataEnd.eval env ctx.ae + s.width.eval env ctx.ae +
      (ToCirc.mWidth s.out).eval env ctx.ae) :
    (∀ a < s.width.eval env ctx.ae, ctx.ab.eval env ctx.ae + a < ctx.mb.eval env ctx.ae) ∧
      (∀ r < (ToCirc.mWidth s.out).eval env ctx.ae,
        ctx.mb.eval env ctx.ae + r < ctx.ma.eval env ctx.ae) ∧
      ctx.ma.eval env ctx.ae < ctx.dim := by
  have he := (GeneratedResourceColumn.correctAt_local _ _ _ _ _ emitted
    de fuel env ctx.ae sc hc).2.2.2.2.2.2.2.2.2
  have hl : (ResourceColumn.Layout.mk (dataEnd.eval env ctx.ae) (s.width.eval env ctx.ae)
      ((ToCirc.mWidth s.out).eval env ctx.ae)).width ≤ ctx.dim := by
    simpa only [he, toN, toI_natCast, Int.toNat_natCast, ResourceColumn.Layout.width,
      ResourceColumn.Layout.parityWire] using hfit
  simpa only [ResourceColumn.Layout.ancBase, ResourceColumn.Layout.recordBase,
    ResourceColumn.Layout.parityWire, ha, hr, hp] using ResourceColumn.Layout.regions _ ctx.dim hl

theorem Stage.access_admission {ctx : Context} {rawGs : PPMGadgetEnv} {saved : QParamPPMAST}
    (s : Stage ctx rawGs saved) (env : VarEnv)
    (origin capacity : SSAReservation.Register → Nat)
    (h : AccessCapacity.AdmittedAt s.out env ctx.ae origin capacity) (choose : List Nat → Bool) :
    AccessSummary.Safe [] (AccessSummary.trace choose env ctx.ae s.out) ∧
      (∀ r, (AccessCapacity.creations r (AccessSummary.trace choose env ctx.ae s.out)).Nodup) ∧
      ∀ event ∈ AccessSummary.trace choose env ctx.ae s.out,
        (AccessCapacity.handleOf event).2 < capacity (AccessCapacity.handleOf event).1 :=
  h.execution choose

#verify_clean Stage.capacity_admission
#verify_clean Stage.access_admission

end FormalRV.QParamSpecPPM.ProductionSavedFrontend
