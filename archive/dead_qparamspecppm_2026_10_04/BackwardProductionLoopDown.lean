import FormalRV.QParamSpecPPM.BackwardProductionRetarget

/-! A descending body may allocate records, retain measured guards, and approximate gates.
The private floor must remain invariant under the loop binder, and every iteration is pinned
to the allocator's actual body and its decreasing interval. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds sourceCommand source_eq)
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.GuardedRegionComposition (ReadsOnly)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (recordStart)
open FormalRV.QParamSpecPPM.ScopedCheckedRunLoops (inside)

def fromBackward {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (out : QParamPPMAST) (after : Cursor) (next : GExpr)
    (lo hi : VarEnv → Nat) (bounds : VarEnv → Bounds) (guards : VarEnv → List Nat)
    (conditions : VarEnv → Prop) (isExact : Bool)
    (error_zero : isExact = true → ∀ env, (bounds env).error = 0)
    (proof : ∀ env, conditions env → ∃ P S : BaseCom ctx.dim,
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        Packet ctx sf st after env (lo env) (hi env) (guards env) src out P S J (bounds env)) :
    Draft ctx sf st src where
  out := out
  after := after
  next := next
  lo := lo
  hi := hi
  bounds := bounds
  guards := guards
  conditions := conditions
  isExact := isExact
  error_zero := error_zero
  produced env h := by
    obtain ⟨P, S, J, pk⟩ := proof env h
    exact ⟨P, S, J, pk.forget⟩
  backward := proof

noncomputable def forRangeDown {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (v : String) (hi : GExpr) (out : QParamPPMAST) (next : GExpr) (bodyCirc : Circ)
    (d : Draft ctx sf (inside st v hi out) body) :
    Draft ctx (sf+1) st (.forRangeDown v hi body) := by
  let p := fun env ↦ (recordPitch v hi (mWidth out)).eval env ctx.ae
  let r := fun env ↦ recordStart ctx.cfg st env ctx.ae
  refine fromBackward (.forRangeDown v hi out) (ScopedCheckedRunLoops.finish st v hi out)
    next r (fun env ↦ r env + p env * hi.eval env ctx.ae)
    (fun env ↦ Bounds.down (fun k ↦ d.bounds ((v, k) :: env)) (hi.eval env ctx.ae))
    (fun env ↦ (List.range (hi.eval env ctx.ae)).reverse.flatMap
      (fun k ↦ d.guards ((v, k) :: env)))
    (fun env ↦ d.out = out ∧ recordLayoutOK v hi out = true ∧
      allocCircAt ctx.ab ctx.mb ctx.ma (.lit 0) (inside st v hi out).base st.cmap out =
        some (bodyCirc, d.after.base, d.after.cmap) ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ r env ∧
      r env + p env * hi.eval env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim ∧
      (∀ k < hi.eval env ctx.ae,
        d.conditions ((v, k) :: env) ∧
        ctx.mb.eval ((v, k) :: env) ctx.ae = ctx.mb.eval env ctx.ae ∧
        d.lo ((v, k) :: env) = r env + p env * k ∧
        d.hi ((v, k) :: env) = r env + p env * (k+1)) ∧
      ∀ i j, j < i → i < hi.eval env ctx.ae →
        ReadsOnly (d.guards ((v, i) :: env))
          (sourceCommand ctx.gs sf ctx.ae ctx.dim ((v, j) :: env) 0 body)) d.isExact
    (fun h env ↦ Bounds.down_error_zero _ _ (fun k ↦ d.error_zero h ((v, k) :: env))) ?_
  intro env h
  classical
  obtain ⟨hout, hlayout, ha, hD, hr, hb, hM, hchild, hread⟩ := h
  let n := hi.eval env ctx.ae
  let e := fun k ↦ (v, k) :: env
  have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
      ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      Packet ctx sf (inside st v hi out) d.after (e k.val)
        (d.lo (e k.val)) (d.hi (e k.val)) (d.guards (e k.val)) body out
        P S J (d.bounds (e k.val)) := by
    intro k
    simpa only [hout] using d.backward (e k.val) (hchild k.val k.isLt).1
  choose P S J hp using chosen
  let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
  let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
  let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
  have hbody : ∀ k < n, Packet ctx sf (inside st v hi out) d.after (e k)
      (d.lo (e k)) (d.hi (e k)) (d.guards (e k)) body out
      (F k) (C k) (I k) (d.bounds (e k)) := by
    intro k hk
    simpa only [F, C, I, dif_pos hk] using hp ⟨k, hk⟩
  refine ⟨_, _, Junk.junkFoldL I (List.range n).reverse id, SourceExecution.At.forRangeDown v hi C
    (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRangeDown_bounded v hi out F bodyCirc hlayout ha
      (fun k hk ↦ (hbody k hk).allocated), ?_⟩
  apply GuardedRegionBackward.foldDown ctx.dim ctx.D (ctx.mb.eval env ctx.ae) ctx.M
    (r env) (p env) n (fun k ↦ d.guards (e k)) F C I
    (fun k ↦ (d.bounds (e k)).error) (fun k ↦ (d.bounds (e k)).targetAmp)
    (fun k ↦ (d.bounds (e k)).idealAmp) (fun k ↦ (d.bounds (e k)).junkAmp) hD hr hb hM
  · intro k hk
    obtain ⟨_, hfloor, hlo, hhi⟩ := hchild k hk
    simpa only [e, hfloor, hlo, hhi] using (hbody k hk).region
  · intro i j hij hi
    have hh := hread i j hij hi
    rw [source_eq (hbody j (by omega)).source] at hh
    exact hh

#verify_clean fromBackward
#verify_clean forRangeDown

end FormalRV.QParamSpecPPM.BackwardProductionDraft
