import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft

/-! Actual allocation outputs of the printed inverse QFT, for attaching its readout. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] generated

theorem exit_names (dim D R M : Nat) : (generated dim D R M).draft.after.names = [] := by
  qppm_kernel_rfl

theorem site_fresh (dim D R M : Nat) :
    "i" ∉ (generated dim D R M).draft.after.next.freeVars [] := by
  apply of_decide_eq_true
  qppm_kernel_rfl

theorem record_fresh (dim D R M : Nat) :
    "i" ∉ (generated dim D R M).draft.records.base.freeVars [] := by
  apply of_decide_eq_true
  qppm_kernel_rfl

theorem record_value (dim D R M : Nat) (env : VarEnv) :
    (generated dim D R M).draft.records.base.eval env [] =
      9 * (GExpr.var "m").eval env [] + 27 * ((GExpr.var "m").eval env [] / 2) := by
  have h : (generated dim D R M).draft.records.base.eval env [] =
      (0 + (GExpr.var "m").eval env [] * 9) +
        ((GExpr.var "m").eval env [] / 2) * 27 := by qppm_kernel_rfl
  omega

theorem intervals (dim D R M : Nat) (env : VarEnv) :
    (generated dim D R M).draft.lo env = R ∧
      (generated dim D R M).draft.hi env =
        R + (generated dim D R M).draft.records.base.eval env [] := by
  constructor
  · qppm_kernel_rfl
  · have h : (generated dim D R M).draft.hi env =
        R + (0 + (GExpr.var "m").eval env [] * 9) +
          27 * ((GExpr.var "m").eval env [] / 2) := by qppm_kernel_rfl
    rw [h, record_value]
    omega

#verify_clean exit_names
#verify_clean site_fresh
#verify_clean record_fresh
#verify_clean record_value
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft
