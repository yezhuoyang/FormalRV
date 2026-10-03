import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForwardAdmission

/-! Scalar resource effects of the printed triangular QFT preserve exact cursor syntax. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorPrintedReadout (printedContext)

theorem site_value (site : GExpr) (env : VarEnv) :
    (exitScope site).next.eval env [] = site.eval env [] + 3 * (GExpr.var "m").eval env [] := by
  simp only [exitScope, addIndex_eval, mulIndex_eval, nexpr_eval, Nat.sub_zero, Nat.mul_comm]

theorem record_value (a : Cursor) (env : VarEnv) :
    (exitRecords a).base.eval env [] = a.base.eval env [] + 9 * (GExpr.var "m").eval env [] := by
  simp only [exitRecords, nexpr_eval, record_step, Nat.sub_zero, Nat.mul_comm]

theorem record_fresh (a : Cursor) (hr : "i" ∉ a.base.freeVars []) :
    "i" ∉ (exitRecords a).base.freeVars [] := by
  have hp : "i" ∉ recordStep.freeVars [] := by
    apply of_decide_eq_true
    qppm_kernel_rfl
  simp [exitRecords, FormalRV.Symbolic.NExpr.freeVars, hr, hp]

theorem intervals (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (hi : "i" ∉ s.next.freeVars []) (hs : "s" ∉ s.next.freeVars []) (env : VarEnv) :
    (certificate dim D R M s a off hi hs).packet.lo env = R + a.base.eval env [] ∧
      (certificate dim D R M s a off hi hs).packet.hi env =
        R + a.base.eval env [] + 9 * (GExpr.var "m").eval env [] := by
  let c := ShorQftEntryLadder.body dim D R M
    ⟨insideSite s.next, []⟩ ⟨insideRecord a.base, a.cmap⟩ off (inside_fresh s.next hs)
  have hc : child dim D R M off ⟨insideSite s.next, []⟩
      ⟨insideRecord a.base, a.cmap⟩ = some c := by
    unfold child
    rw [dif_pos (inside_fresh s.next hs)]
  have hb : (FormalRV.QParam.ExprBounds.upperBound "i" (.var "m") c.width).isSome =
      true := by rw [ShorQftEntryLadder.width_same]; exact bounded
  have h := CertifiedPacket.deriveLoop_intervals (ctx := printedContext dim D R M)
    (sf := 30) (tf := 126) (s0 := s) (r0 := a) "i" (.lit 0) (.var "m") count
    (child dim D R M off) (.lit 3) footprint (hygiene s.next hi) c hc
    (ShorQftEntryLadder.width_same ..) hb (certificate dim D R M s a off hi hs)
    (Option.some_get _).symm env
  change _ = _ ∧ _ = R + a.base.eval env [] + recordStep.eval env [] *
    (GExpr.var "m").eval env [] at h
  simpa only [record_step] using h

#verify_clean site_value
#verify_clean record_value
#verify_clean record_fresh
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryForward
