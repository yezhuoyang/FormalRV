import FormalRV.QParamSpecPPM.BackwardProductionLoopDown
import FormalRV.QParamSpecPPM.GuardedBackwardLoopH

/-! The stronger local certificate composes through both ascending loop associations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds sourceCommand source_eq)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedRegionComposition (ReadsOnly)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (recordStart)
open FormalRV.QParamSpecPPM.ScopedPacketProducer (loopInside loopAfter)

noncomputable def forRange {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (v : String) (lo hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (loopInside st v lo hi out) body) :
    Draft ctx (sf+1) st (.forRange v lo hi body) := by
  let p := fun env ↦ (recordPitch v hi (mWidth out)).eval env ctx.ae
  let r := fun env ↦ recordStart ctx.cfg st env ctx.ae
  refine fromBackward (.forRange v lo hi out) (loopAfter st v lo hi out)
    next r (fun env ↦ r env + p env * (hi.eval env ctx.ae - lo.eval env ctx.ae))
    (fun env ↦ Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
      (hi.eval env ctx.ae - lo.eval env ctx.ae))
    (fun env ↦ (List.range (hi.eval env ctx.ae - lo.eval env ctx.ae)).flatMap
      (fun k ↦ d.guards ((v, lo.eval env ctx.ae + k) :: env)))
    (fun env ↦ d.out = out ∧ recordLayoutOK v hi out = true ∧
      allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (loopInside st v lo hi out).base st.cmap out =
        some (bodyCirc, d.after.base, d.after.cmap) ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ r env ∧
      r env + p env * (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧ ctx.M < ctx.dim ∧
      (∀ k < (hi.eval env ctx.ae - lo.eval env ctx.ae),
        d.conditions ((v, lo.eval env ctx.ae + k) :: env) ∧
        ctx.mb.eval ((v, lo.eval env ctx.ae + k) :: env) ctx.ae = ctx.mb.eval env ctx.ae ∧
        d.lo ((v, lo.eval env ctx.ae + k) :: env) = r env + p env * k ∧
        d.hi ((v, lo.eval env ctx.ae + k) :: env) = r env + p env * (k+1)) ∧
      ∀ i j, i < j → j < (hi.eval env ctx.ae - lo.eval env ctx.ae) →
        ReadsOnly (d.guards ((v, lo.eval env ctx.ae + i) :: env))
          (sourceCommand ctx.gs sf ctx.ae ctx.dim ((v, lo.eval env ctx.ae + j) :: env) 0 body))
    d.isExact
    (fun h env ↦ Bounds.loop_error_zero _ _
      (fun k ↦ d.error_zero h ((v, lo.eval env ctx.ae + k) :: env))) ?_
  intro env h
  classical
  obtain ⟨hout, hlayout, ha, hD, hr, hb, hM, hchild, hread⟩ := h
  let n := (hi.eval env ctx.ae - lo.eval env ctx.ae)
  let e := fun k ↦ (v, lo.eval env ctx.ae + k) :: env
  have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      Packet ctx sf (loopInside st v lo hi out) d.after (e k.val)
        (d.lo (e k.val)) (d.hi (e k.val)) (d.guards (e k.val)) body out
        P S J (d.bounds (e k.val)) := by
    intro k
    simpa only [hout] using d.backward (e k.val) (hchild k.val k.isLt).1
  choose P S J hp using chosen
  let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
  let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
  let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
  have hbody : ∀ k < n, Packet ctx sf (loopInside st v lo hi out) d.after (e k)
      (d.lo (e k)) (d.hi (e k)) (d.guards (e k)) body out
      (F k) (C k) (I k) (d.bounds (e k)) := by
    intro k hk
    simpa only [F, C, I, dif_pos hk] using hp ⟨k, hk⟩
  refine ⟨_, _, Junk.junkFoldL I (List.range n) id, SourceExecution.At.forRange v lo hi C
    (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRange_bounded v lo hi out F bodyCirc hlayout ha
      (fun k hk ↦ (hbody k hk).allocated), ?_⟩
  apply GuardedRegionBackward.range ctx.dim ctx.D (ctx.mb.eval env ctx.ae) ctx.M
    (r env) (p env) n (fun k ↦ d.guards (e k)) F C I
    (fun k ↦ (d.bounds (e k)).error) (fun k ↦ (d.bounds (e k)).targetAmp)
    (fun k ↦ (d.bounds (e k)).idealAmp) (fun k ↦ (d.bounds (e k)).junkAmp) hD hr hb hM
  · intro k hk
    obtain ⟨_, hfloor, hlo, hhi⟩ := hchild k hk
    simpa only [e, hfloor, hlo, hhi] using (hbody k hk).region
  · intro i j hij hj
    have hh := hread i j hij hj
    rw [source_eq (hbody j hj).source] at hh
    exact hh

noncomputable def forRangeH {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (v : String) (lo hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (loopInside st v lo hi out) body) :
    Draft ctx (sf+1) st (.forRangeH v lo hi body) := by
  let p := fun env ↦ (recordPitch v hi (mWidth out)).eval env ctx.ae
  let r := fun env ↦ recordStart ctx.cfg st env ctx.ae
  refine fromBackward (.forRangeH v lo hi out) (loopAfter st v lo hi out)
    next r (fun env ↦ r env + p env * (hi.eval env ctx.ae - lo.eval env ctx.ae))
    (fun env ↦ Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
      (hi.eval env ctx.ae - lo.eval env ctx.ae))
    (fun env ↦ (List.range (hi.eval env ctx.ae - lo.eval env ctx.ae)).flatMap
      (fun k ↦ d.guards ((v, lo.eval env ctx.ae + k) :: env)))
    (fun env ↦ d.out = out ∧ recordLayoutOK v hi out = true ∧
      allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (loopInside st v lo hi out).base st.cmap out =
        some (bodyCirc, d.after.base, d.after.cmap) ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ r env ∧
      r env + p env * (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧ ctx.M < ctx.dim ∧
      (∀ k < (hi.eval env ctx.ae - lo.eval env ctx.ae),
        d.conditions ((v, lo.eval env ctx.ae + k) :: env) ∧
        ctx.mb.eval ((v, lo.eval env ctx.ae + k) :: env) ctx.ae = ctx.mb.eval env ctx.ae ∧
        d.lo ((v, lo.eval env ctx.ae + k) :: env) = r env + p env * k ∧
        d.hi ((v, lo.eval env ctx.ae + k) :: env) = r env + p env * (k+1)) ∧
      ∀ i j, i < j → j < (hi.eval env ctx.ae - lo.eval env ctx.ae) →
        ReadsOnly (d.guards ((v, lo.eval env ctx.ae + i) :: env))
          (sourceCommand ctx.gs sf ctx.ae ctx.dim ((v, lo.eval env ctx.ae + j) :: env) 0 body))
    d.isExact
    (fun h env ↦ Bounds.loop_error_zero _ _
      (fun k ↦ d.error_zero h ((v, lo.eval env ctx.ae + k) :: env))) ?_
  intro env h
  classical
  obtain ⟨hout, hlayout, ha, hD, hr, hb, hM, hchild, hread⟩ := h
  let n := (hi.eval env ctx.ae - lo.eval env ctx.ae)
  let e := fun k ↦ (v, lo.eval env ctx.ae + k) :: env
  have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      Packet ctx sf (loopInside st v lo hi out) d.after (e k.val)
        (d.lo (e k.val)) (d.hi (e k.val)) (d.guards (e k.val)) body out
        P S J (d.bounds (e k.val)) := by
    intro k
    simpa only [hout] using d.backward (e k.val) (hchild k.val k.isLt).1
  choose P S J hp using chosen
  let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
  let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
  let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
  have hbody : ∀ k < n, Packet ctx sf (loopInside st v lo hi out) d.after (e k)
      (d.lo (e k)) (d.hi (e k)) (d.guards (e k)) body out
      (F k) (C k) (I k) (d.bounds (e k)) := by
    intro k hk
    simpa only [F, C, I, dif_pos hk] using hp ⟨k, hk⟩
  refine ⟨_, _, Junk.junkFoldL I (List.range n) id, SourceExecution.At.forRangeH v lo hi C
    (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRangeH_bounded v lo hi out F bodyCirc hlayout ha
      (fun k hk ↦ (hbody k hk).allocated), ?_⟩
  apply GuardedRegionBackward.region_foldr F C I
    (fun k ↦ (d.bounds (e k)).error) (fun k ↦ (d.bounds (e k)).targetAmp)
    (fun k ↦ (d.bounds (e k)).idealAmp) (fun k ↦ (d.bounds (e k)).junkAmp)
    (fun k ↦ d.guards (e k)) hD hr hb hM
  · intro k hk
    obtain ⟨_, hfloor, hlo, hhi⟩ := hchild k hk
    simpa only [e, hfloor, hlo, hhi] using (hbody k hk).region
  · intro i j hij hj
    have hh := hread i j hij hj
    rw [source_eq (hbody j hj).source] at hh
    exact hh

#verify_clean forRange
#verify_clean forRangeH

end FormalRV.QParamSpecPPM.BackwardProductionDraft
