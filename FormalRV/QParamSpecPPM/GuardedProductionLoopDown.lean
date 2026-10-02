import FormalRV.QParamSpecPPM.GuardedProductionStructure
import FormalRV.QParamSpecPPM.ScopedGuardedLoopDown
import FormalRV.QParamSpecPPM.GuardedDescendingRun

/-! Automatic descending composition for bodies with an empty private-record interval.
The generated conditions retain body proofs, actual allocation, and decreasing guard order. -/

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
open FormalRV.QParamSpecPPM.ScopedCheckedRunLoops (inside)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

noncomputable def forRangeDownSame {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (v : String) (hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (inside st v hi out) body) :
    Draft ctx (sf+1) st (.forRangeDown v hi body) where
  out := .forRangeDown v hi out
  after := ScopedCheckedRunLoops.finish st v hi out
  next := next
  lo env := recordStart ctx.cfg st env ctx.ae
  hi env := recordStart ctx.cfg st env ctx.ae
  bounds env := Bounds.down (fun k ↦ d.bounds ((v, k) :: env))
    (hi.eval env ctx.ae)
  guards env := (List.range (hi.eval env ctx.ae)).reverse.flatMap
    (fun k ↦ d.guards ((v, k) :: env))
  conditions env :=
    d.out = out ∧ recordLayoutOK v hi out = true ∧
    allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (inside st v hi out).base st.cmap out =
      some (bodyCirc, d.after.base, d.after.cmap) ∧
    ctx.D ≤ recordStart ctx.cfg st env ctx.ae ∧
    recordStart ctx.cfg st env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim ∧
    (∀ k < hi.eval env ctx.ae,
      d.conditions ((v, k) :: env) ∧
      d.lo ((v, k) :: env) = recordStart ctx.cfg st env ctx.ae ∧
      d.hi ((v, k) :: env) = recordStart ctx.cfg st env ctx.ae) ∧
    ∀ i j, j < i → i < hi.eval env ctx.ae →
      ReadsOnly (d.guards ((v, i) :: env))
        (sourceCommand ctx.gs sf ctx.ae ctx.dim ((v, j) :: env) 0 body)
  isExact := d.isExact
  error_zero h env := Bounds.down_error_zero _ _
    (fun k ↦ d.error_zero h ((v, k) :: env))
  produced env h := by
    classical
    obtain ⟨hout, hlayout, ha, hD, hr, hM, hchild, hread⟩ := h
    let n := hi.eval env ctx.ae
    let r := recordStart ctx.cfg st env ctx.ae
    let e := fun k ↦ (v, k) :: env
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
        ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        Packet ctx.gs sf ctx.cfg (inside st v hi out) d.after ctx.ae ctx.dim
          (e k.val) 0 ctx.D ctx.M r r (d.guards (e k.val))
          body out P S J (d.bounds (e k.val)).error (d.bounds (e k.val)).targetAmp
          (d.bounds (e k.val)).idealAmp (d.bounds (e k.val)).junkAmp := by
      intro k
      obtain ⟨hc, hlo, hhi⟩ := hchild k.val k.isLt
      simpa only [e, r, hout, hlo, hhi] using d.produced (e k.val) hc
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    have hbody : ∀ k < n,
        Packet ctx.gs sf ctx.cfg (inside st v hi out) d.after ctx.ae ctx.dim
          (e k) 0 ctx.D ctx.M r r (d.guards (e k)) body out
          (F k) (C k) (I k) (d.bounds (e k)).error (d.bounds (e k)).targetAmp
          (d.bounds (e k)).idealAmp (d.bounds (e k)).junkAmp := by
      intro k hk
      simpa only [F, C, I, dif_pos hk] using hp ⟨k, hk⟩
    refine ⟨_, _, _, Packet.forRangeDown_same v hi d.after bodyCirc r
      (fun k ↦ d.guards (e k)) F C I (fun k ↦ (d.bounds (e k)).error)
      (fun k ↦ (d.bounds (e k)).targetAmp) (fun k ↦ (d.bounds (e k)).idealAmp)
      (fun k ↦ (d.bounds (e k)).junkAmp) hlayout ha hD hr hM hbody ?_⟩
    intro i j hij hi
    have hh := hread i j hij hi
    rw [source_eq (hbody j (by omega)).source] at hh
    exact hh

#verify_clean forRangeDownSame

end FormalRV.QParamSpecPPM.GuardedProductionDraft
