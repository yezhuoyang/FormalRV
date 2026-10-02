import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAtExits
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryReversalAdmission

/-! Resource totals for the complete retained printed QFT, measured from the caller entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation

theorem record_value (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (called dim D R M s a off hi hs).packet.records.base.eval env [] =
      a.base.eval env [] + 9 * (GExpr.var "m").eval env [] +
        27 * ((GExpr.var "m").eval env [] / 2) := by
  rw [(exits dim D R M s a off hi hs).2]
  change (ShorQftEntryForward.exitRecords a).base.eval env [] +
    (ShorQftEntryReversal.hi.eval env [] - 0) *
      ShorQftEntryReversal.recordStep.eval env [] = _
  rw [ShorQftEntryForward.record_value, ShorQftEntryReversal.record_step]
  simp only [ShorQftEntryReversal.hi, nexpr_eval, Nat.sub_zero, Nat.mul_comm]

theorem intervals (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (called dim D R M s a off hi hs).packet.lo env = R + a.base.eval env [] ∧
      (called dim D R M s a off hi hs).packet.hi env =
        R + (called dim D R M s a off hi hs).packet.records.base.eval env [] := by
  let entry : Scope := ⟨s.next, []⟩
  let x := ShorQftEntryForward.certificate dim D R M entry a off hi hs
  let hy := reversal_fresh dim D R M entry a off hi hs
  constructor
  · exact (ShorQftEntryForward.intervals dim D R M entry a off hi hs env).1
  · change (ShorQftEntryReversal.certificate dim D R M x.packet.after x.packet.records off
      hy).packet.hi env = _
    rw [(ShorQftEntryReversal.intervals dim D R M x.packet.after x.packet.records off hy
      env).2, record_value]
    have hr : x.packet.records.base.eval env [] =
        a.base.eval env [] + 9 * (GExpr.var "m").eval env [] := by
      rw [(ShorQftEntryForward.exits dim D R M entry a off hi hs).2]
      exact ShorQftEntryForward.record_value a env
    rw [hr]
    omega

#verify_clean record_value
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftAt
