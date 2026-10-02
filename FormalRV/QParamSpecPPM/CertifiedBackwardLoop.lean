import FormalRV.QParamSpecPPM.CertifiedBackwardLocal
import FormalRV.QParamSpecPPM.CertifiedFrontend

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedBackwardLocal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

def atEntry {ctx sf tf s0 r0 s1 r1 off src target}
    (c : Certificate ctx sf tf s0 r0 off src target) (hs : s0 = s1) (hr : r0 = r1) :
    Certificate ctx sf tf s1 r1 off src target where
  packet := {
    after := c.packet.after
    records := c.packet.records
    lo := c.packet.lo
    hi := c.packet.hi
    bounds := c.packet.bounds
    conditions := c.packet.conditions
    isExact := c.packet.isExact
    error_zero := c.packet.error_zero
    produced := by subst s1; subst r1; exact c.packet.produced }
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := by subst s1; exact c.scope_eq
  allocated := by subst r1; exact c.allocated
  width_eq := c.width_eq

noncomputable def forRangeDown {ctx sf tf s0 r0 off src body v hi}
    (layout : DownLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v hi body)
    (c : Certificate ctx sf tf layout.inside layout.recordInside off src body)
    (hs : c.packet.after = layout.bodyScope) (hr : c.packet.records = layout.bodyAfter)
    (start pitch : VarEnv → Nat) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeDown v hi src) (.forRangeDown v hi body) where
  packet := CitedBackwardDraft.forRangeDown layout c.packet hs hr start pitch
  out := .forRangeDown v hi layout.out
  circ := .forRangeDown v hi layout.bodyCirc
  width := .mul hi (recordPitch v hi (mWidth layout.out))
  scope_eq := by
    simp [inlineAt, layout.count, layout.footprint, layout.hygiene, layout.scope]
    constructor <;> rfl
  allocated := by
    have ha := layout.allocation
    simp only [ProductionDraft.Context.cfgAt] at ha
    simp [allocCircAt, layout.recordLayout, ha]
    constructor <;> rfl
  width_eq := rfl

noncomputable def deriveLoop {ctx sf tf s0 r0 off src body}
    (v : String) (hi : GExpr)
    (count : CitedScopeSummary.Summary ctx.pgs tf ⟨.lit 0, []⟩ body)
    (child : (s : Scope) → (r : Cursor) → Option (Certificate ctx sf tf s r off src body)) :
    Option (Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeDown v hi src) (.forRangeDown v hi body)) := by
  exact do
    match hf : loopFootprint v hi count.after.next with
    | none => none
    | some pitch =>
      if hy : loopLayoutOK v (.lit 0) s0.next pitch = true then do
        let s : Scope := ⟨addIndex s0.next (mulIndex (.var v) pitch), []⟩
        let r : Cursor :=
          ⟨.add r0.base (.mul (.var v) (recordPitch v hi count.records)), r0.cmap⟩
        let c ← child s r
        if hw : c.width = count.records then
          if hb : (FormalRV.QParam.ExprBounds.upperBound v hi c.width).isSome = true then
            let allocation : CitedAllocationSummary.Summary (ctx.cfgAt off)
                ⟨.add r0.base (.mul (.var v) (recordPitch v hi c.width)), r0.cmap⟩
                c.out := {
              circ := c.circ
              after := c.packet.records
              allocation := by simpa only [hw] using c.allocated }
            let layout := CitedAllocationSummary.downLayout count pitch hf hy
              c.forget.scopeSummary hb allocation
            let hr : r = layout.recordInside := by
              change r = ⟨.add r0.base (.mul (.var v) (recordPitch v hi (mWidth c.out))), r0.cmap⟩
              rw [c.width_eq, hw]
            let c' := atEntry c (show s = layout.inside from rfl) hr
            let start := fun env ↦ ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
            let step := fun env ↦ (recordPitch v hi (mWidth layout.out)).eval env ctx.ae
            some (forRangeDown layout c' rfl rfl start step)
          else none
        else none
      else none

noncomputable def loop (ctx : ProductionDraft.Context) :
    CertifiedFrontend.Local ctx
  | sf + 1, tf + 1, s0, r0, off, .forRangeDown v hi src, .forRangeDown w upper target =>
    if hv : w = v then
      if hh : upper = hi then do
        let c ← build ctx sf tf ⟨.lit 0, []⟩ r0 off src target
        let result ← deriveLoop (s0 := s0) (r0 := r0) v hi c.forget.scopeSummary
          (fun s r ↦ build ctx sf tf s r off src target)
        return (by cases hv; cases hh; exact result.forget)
      else none
    else none
  | _, _, _, _, _, _, _ => none

#verify_clean atEntry
#verify_clean forRangeDown
#verify_clean deriveLoop
#verify_clean loop
end FormalRV.QParamSpecPPM.CertifiedBackwardLocal

