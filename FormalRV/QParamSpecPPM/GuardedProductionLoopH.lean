import FormalRV.QParamSpecPPM.GuardedProductionStructure
import FormalRV.QParamSpecPPM.ScopedGuardedLoopH

/-! Generated obligations for guarded right-associated loops. Bounds, reads of prior
controls, zero-trip layout admission, and symbolic iteration parameters are preserved. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds sourceCommand source_eq)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedGuardedPacket
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.ScopedRunIntervals (recordStart)
open FormalRV.QParamSpecPPM.ScopedPacketProducer (loopInside loopAfter)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

noncomputable def forRangeH {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (v : String) (lo hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (loopInside st v lo hi out) body) :
    Draft ctx (sf+1) st (.forRangeH v lo hi body) where
  out := .forRangeH v lo hi out
  after := loopAfter st v lo hi out
  next := next
  lo env := recordStart ctx.cfg st env ctx.ae
  hi env := recordStart ctx.cfg st env ctx.ae +
    (recordPitch v hi (mWidth out)).eval env ctx.ae * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  guards env := (List.range (hi.eval env ctx.ae - lo.eval env ctx.ae)).flatMap
    (fun k ↦ d.guards ((v, lo.eval env ctx.ae + k) :: env))
  conditions env :=
    d.out = out ∧ recordLayoutOK v hi out = true ∧
    allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (loopInside st v lo hi out).base st.cmap out =
      some (bodyCirc, d.after.base, d.after.cmap) ∧
    ctx.D ≤ recordStart ctx.cfg st env ctx.ae ∧
    recordStart ctx.cfg st env ctx.ae + (recordPitch v hi (mWidth out)).eval env ctx.ae *
      (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧ ctx.M < ctx.dim ∧
    (∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      d.conditions ((v, lo.eval env ctx.ae + k) :: env) ∧
      d.lo ((v, lo.eval env ctx.ae + k) :: env) = recordStart ctx.cfg st env ctx.ae +
        (recordPitch v hi (mWidth out)).eval env ctx.ae * k ∧
      d.hi ((v, lo.eval env ctx.ae + k) :: env) = recordStart ctx.cfg st env ctx.ae +
        (recordPitch v hi (mWidth out)).eval env ctx.ae * (k+1)) ∧
    ∀ i j, i < j → j < hi.eval env ctx.ae - lo.eval env ctx.ae →
      ReadsOnly (d.guards ((v, lo.eval env ctx.ae + i) :: env))
        (sourceCommand ctx.gs sf ctx.ae ctx.dim ((v, lo.eval env ctx.ae + j) :: env) 0 body)
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _
    (fun k ↦ d.error_zero h ((v, lo.eval env ctx.ae + k) :: env))
  produced env h := by
    classical
    obtain ⟨hout, hlayout, ha, hD, hr, hM, hchild, hread⟩ := h
    let n := hi.eval env ctx.ae - lo.eval env ctx.ae
    let r := recordStart ctx.cfg st env ctx.ae
    let p := (recordPitch v hi (mWidth out)).eval env ctx.ae
    let e := fun k ↦ (v, lo.eval env ctx.ae + k) :: env
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
        ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        Packet ctx.gs sf ctx.cfg (loopInside st v lo hi out) d.after ctx.ae ctx.dim
          (e k.val) 0 ctx.D ctx.M (r+p*k.val) (r+p*(k.val+1)) (d.guards (e k.val))
          body out P S J (d.bounds (e k.val)).error (d.bounds (e k.val)).targetAmp
          (d.bounds (e k.val)).idealAmp (d.bounds (e k.val)).junkAmp := by
      intro k
      obtain ⟨hc, hlo, hhi⟩ := hchild k.val k.isLt
      simpa only [e, r, p, hout, hlo, hhi] using d.produced (e k.val) hc
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    have hbody : ∀ k < n,
        Packet ctx.gs sf ctx.cfg (loopInside st v lo hi out) d.after ctx.ae ctx.dim
          (e k) 0 ctx.D ctx.M (r+p*k) (r+p*(k+1)) (d.guards (e k)) body out
          (F k) (C k) (I k) (d.bounds (e k)).error (d.bounds (e k)).targetAmp
          (d.bounds (e k)).idealAmp (d.bounds (e k)).junkAmp := by
      intro k hk
      simpa only [F, C, I, dif_pos hk] using hp ⟨k, hk⟩
    refine ⟨_, _, _, Packet.forRangeH v lo hi d.after bodyCirc r p
      (fun k ↦ d.guards (e k)) F C I (fun k ↦ (d.bounds (e k)).error)
      (fun k ↦ (d.bounds (e k)).targetAmp) (fun k ↦ (d.bounds (e k)).idealAmp)
      (fun k ↦ (d.bounds (e k)).junkAmp) hlayout ha hD hr hM hbody ?_⟩
    intro i j hij hj
    have hh := hread i j hij hj
    rw [source_eq (hbody j hj).source] at hh
    exact hh

#verify_clean forRangeH

end FormalRV.QParamSpecPPM.GuardedProductionDraft
