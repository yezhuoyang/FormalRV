import FormalRV.QParamSpecPPM.CertifiedPacket

/-! Loop compilation retains unconditional layout evidence and the exact generated admission
conditions. The body certificate supplies allocation metadata together with its semantics. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedPacket

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

def atEntry {ctx sf tf s0 r0 s1 r1 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) (hs : s0 = s1) (hr : r0 = r1) :
    Certificate ctx sf tf s1 r1 off src target where
  packet := CitedPacketDraft.atEntry c.packet hs hr
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := by subst s1; exact c.scope_eq
  allocated := by subst r1; exact c.allocated
  width_eq := c.width_eq

def forRange {ctx sf tf s0 r0 off src body v lo hi}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (c : Certificate ctx sf tf layout.inside layout.recordInside off src body)
    (hs : c.packet.after = layout.bodyScope) (hr : c.packet.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRange v lo hi src) (.forRange v lo hi body) where
  packet := CitedPacketDraft.forRange layout c.packet hs hr start pitch
  out := .forRange v lo hi layout.out
  circ := .forRange v lo hi layout.bodyCirc
  width := .mul (.sub hi lo) (recordPitch v hi (mWidth layout.out))
  scope_eq := by
    simp [inlineAt, layout.count, layout.footprint, layout.hygiene, layout.scope]
    constructor <;> rfl
  allocated := by
    have ha := layout.allocation
    simp only [ProductionDraft.Context.cfgAt] at ha
    simp [allocCircAt, layout.recordLayout, ha]
    constructor <;> rfl
  width_eq := rfl

def forRangeH {ctx sf tf s0 r0 off src body v lo hi}
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (c : Certificate ctx sf tf layout.inside layout.recordInside off src body)
    (hs : c.packet.after = layout.bodyScope) (hr : c.packet.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeH v lo hi src) (.forRangeH v lo hi body) where
  packet := CitedPacketDraft.forRangeH layout c.packet hs hr start pitch
  out := .forRangeH v lo hi layout.out
  circ := .forRangeH v lo hi layout.bodyCirc
  width := .mul (.sub hi lo) (recordPitch v hi (mWidth layout.out))
  scope_eq := by
    simp [inlineAt, layout.count, layout.footprint, layout.hygiene, layout.scope]
    constructor <;> rfl
  allocated := by
    have ha := layout.allocation
    simp only [ProductionDraft.Context.cfgAt] at ha
    simp [allocCircAt, layout.recordLayout, ha]
    constructor <;> rfl
  width_eq := rfl

/-- Infer the loop layout from a counting certificate and a body family. Missing counting,
capture, width or allocation evidence causes refusal even when the runtime trip count is zero. -/
noncomputable def deriveLoop {ctx sf tf s0 r0 off src body}
    (right : Bool) (v : String) (lo hi : GExpr)
    (count : CitedScopeSummary.Summary ctx.pgs tf ⟨.lit 0, []⟩ body)
    (child : (s : Scope) → (r : Cursor) → Option (Certificate ctx sf tf s r off src body)) :
    Option (Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (if right then .forRangeH v lo hi src else .forRange v lo hi src)
      (if right then .forRangeH v lo hi body else .forRange v lo hi body)) := by
  exact do
    match hf : loopFootprint v hi count.after.next with
    | none => none
    | some pitch =>
      if hy : loopLayoutOK v lo s0.next pitch = true then do
        let s : Scope := ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) pitch), []⟩
        let r : Cursor :=
          ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi count.records)), r0.cmap⟩
        let c ← child s r
        if hw : c.width = count.records then
          if hb : (FormalRV.QParam.ExprBounds.upperBound v hi c.width).isSome = true then
            let allocation : CitedAllocationSummary.Summary (ctx.cfgAt off)
                ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi c.width)), r0.cmap⟩
                c.out := {
              circ := c.circ
              after := c.packet.records
              allocation := by simpa only [hw] using c.allocated }
            let layout := CitedAllocationSummary.loopLayout count pitch hf hy
              c.scopeSummary hb allocation
            let hr : r = layout.recordInside := by
              change r = ⟨.add r0.base
                (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth c.out))), r0.cmap⟩
              rw [c.width_eq, hw]
            let c' := atEntry c (show s = layout.inside from rfl) hr
            let start := fun env ↦ ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
            let step := fun env ↦ (recordPitch v hi (mWidth layout.out)).eval env ctx.ae
            match right with
            | true => some (forRangeH layout c' rfl rfl start step)
            | false => some (forRange layout c' rfl rfl start step)
          else none
        else none
      else none

#verify_clean atEntry
#verify_clean forRange
#verify_clean forRangeH
#verify_clean deriveLoop

end FormalRV.QParamSpecPPM.CertifiedPacket
