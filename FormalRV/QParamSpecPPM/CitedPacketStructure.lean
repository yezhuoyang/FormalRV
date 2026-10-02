import FormalRV.QParamSpecPPM.CitedPacketDraft
import FormalRV.QParamSpecPPM.CitedLoopDraft

/-! Packet-backed placement and loop assembly using the existing semantic rules.
The child retains its exact syntax and placement; loop errors use the full Bounds recurrence. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedPacketDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM ContextualAllocation CitedCallSemantics
open ScopedProductionCore (Bounds)

def embed {ctx sf tf s0 r0 off src target} (shift : GExpr)
    (d : Draft ctx sf tf s0 r0 (.add off shift) src
      (target.substEWithAvoid (shift.freeVars []) [])) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off (.embed shift src) (.embed shift target) where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.produced env h
    exact ⟨P, S, J, hp.embed shift⟩

def forRange {ctx sf tf s0 r0 off src body v lo hi}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRange v lo hi src) (.forRange v lo hi body) where
  after := layout.after
  records := layout.recordAfter
  lo := start
  hi env := start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  conditions env := ctx.D ≤ start env ∧
    start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧
    ctx.M < ctx.dim ∧ ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      let inner := (v, lo.eval env ctx.ae + k) :: env
      off.eval inner ctx.ae = off.eval env ctx.ae ∧
      d.lo inner = start env + pitch env * k ∧
      d.hi inner = start env + pitch env * (k + 1) ∧ d.conditions inner
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _ (fun _ ↦ d.error_zero h _)
  produced env h := by
    classical
    let n := hi.eval env ctx.ae - lo.eval env ctx.ae
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
        ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        CitedCallPacket.Packet ctx.gs ctx.pgs sf tf (ctx.cfgAt off)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter
          ctx.ae ctx.dim ((v, lo.eval env ctx.ae + k.val) :: env)
          (off.eval env ctx.ae) ctx.D ctx.M (start env + pitch env * k.val)
          (start env + pitch env * (k.val + 1)) src body P S J
          (d.bounds ((v, lo.eval env ctx.ae + k.val) :: env)) := by
      intro k
      obtain ⟨hoff, hlo, hhi, hc⟩ := h.2.2.2 k.val k.isLt
      obtain ⟨P, S, J, hp⟩ := d.produced _ hc
      rw [ancillas, records, hoff, hlo, hhi] at hp
      exact ⟨P, S, J, hp⟩
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    refine ⟨_, _, _, CitedCallPacket.Packet.forRange layout F C I
      (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env)) h.1 h.2.1 h.2.2.1 ?_⟩
    intro k hk
    have hk' : k < n := hk
    simpa only [F, C, I, dif_pos hk'] using hp ⟨k, hk'⟩

def forRangeH {ctx sf tf s0 r0 off src body v lo hi}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeH v lo hi src) (.forRangeH v lo hi body) where
  after := layout.after
  records := layout.recordAfter
  lo := start
  hi env := start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae)
  bounds env := Bounds.loop (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env))
    (hi.eval env ctx.ae - lo.eval env ctx.ae)
  conditions env := ctx.D ≤ start env ∧
    start env + pitch env * (hi.eval env ctx.ae - lo.eval env ctx.ae) ≤ ctx.M ∧
    ctx.M < ctx.dim ∧ ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
      let inner := (v, lo.eval env ctx.ae + k) :: env
      off.eval inner ctx.ae = off.eval env ctx.ae ∧
      d.lo inner = start env + pitch env * k ∧
      d.hi inner = start env + pitch env * (k + 1) ∧ d.conditions inner
  isExact := d.isExact
  error_zero h env := Bounds.loop_error_zero _ _ (fun _ ↦ d.error_zero h _)
  produced env h := by
    classical
    let n := hi.eval env ctx.ae - lo.eval env ctx.ae
    have chosen : ∀ k : Fin n, ∃ P S : BaseCom ctx.dim,
        ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
        CitedCallPacket.Packet ctx.gs ctx.pgs sf tf (ctx.cfgAt off)
          layout.inside layout.bodyScope layout.recordInside layout.bodyAfter
          ctx.ae ctx.dim ((v, lo.eval env ctx.ae + k.val) :: env)
          (off.eval env ctx.ae) ctx.D ctx.M (start env + pitch env * k.val)
          (start env + pitch env * (k.val + 1)) src body P S J
          (d.bounds ((v, lo.eval env ctx.ae + k.val) :: env)) := by
      intro k
      obtain ⟨hoff, hlo, hhi, hc⟩ := h.2.2.2 k.val k.isLt
      obtain ⟨P, S, J, hp⟩ := d.produced _ hc
      rw [ancillas, records, hoff, hlo, hhi] at hp
      exact ⟨P, S, J, hp⟩
    choose P S J hp using chosen
    let F := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else Com.cskip
    let C := fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Com.cskip
    let I := fun k ↦ if hk : k < n then J ⟨k, hk⟩ else id
    refine ⟨_, _, _, CitedCallPacket.Packet.forRangeH layout F C I
      (fun k ↦ d.bounds ((v, lo.eval env ctx.ae + k) :: env)) h.1 h.2.1 h.2.2.1 ?_⟩
    intro k hk
    have hk' : k < n := hk
    simpa only [F, C, I, dif_pos hk'] using hp ⟨k, hk'⟩

private instance : DecidableEq Scope := fun a b ↦
  decidable_of_iff (a.next = b.next ∧ a.names = b.names) (by
    cases a; cases b; simp only [Scope.mk.injEq])

private instance : DecidableEq Cursor := fun a b ↦
  decidable_of_iff (a.base = b.base ∧ a.cmap = b.cmap) (by
    cases a; cases b; simp only [Cursor.mk.injEq])

def assemble {ctx sf tf s0 r0 off src body v lo hi} (rightAssociated : Bool)
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body) :
    Option (Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (if rightAssociated then .forRangeH v lo hi src else .forRange v lo hi src)
      (if rightAssociated then .forRangeH v lo hi body else .forRange v lo hi body)) :=
  if hs : d.after = layout.bodyScope then
    if hr : d.records = layout.bodyAfter then
      let start := fun env ↦ ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
      let pitch := fun env ↦ (ToCirc.recordPitch v hi (ToCirc.mWidth layout.out)).eval env ctx.ae
      match rightAssociated with
      | true => some (CitedPacketDraft.forRangeH layout d hs hr start pitch)
      | false => some (CitedPacketDraft.forRange layout d hs hr start pitch)
    else Option.none
  else Option.none

#verify_clean embed
#verify_clean forRange
#verify_clean forRangeH
#verify_clean assemble

end FormalRV.QParamSpecPPM.CitedPacketDraft
