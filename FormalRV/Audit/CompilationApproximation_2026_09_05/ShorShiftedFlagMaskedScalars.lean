import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMaskedOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem record_step_eval (env : VarEnv) : recordStep.eval env [] = 63 := by
  qppm_kernel_rfl

theorem record_step_free : recordStep.freeVars [] = [] := by qppm_kernel_rfl

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (exitScope site).next.eval env [] =
      site.eval env [] + 21 * (GExpr.var "bits").eval env [] := by
  simp [exitScope, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    nexpr_eval, Nat.mul_comm]

theorem record_eval (cmap : ToCirc.CMap) (record : GExpr) (env : VarEnv) :
    (exitRecords cmap record).base.eval env [] =
      record.eval env [] + 63 * (GExpr.var "bits").eval env [] := by
  simp only [exitRecords, nexpr_eval, record_step_eval, Nat.sub_zero, Nat.mul_comm]

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (exitScope site).next.freeVars [] := by
  unfold exitScope ScopedCalls.addIndex
  split <;> simp_all [ScopedCalls.mulIndex, FormalRV.Symbolic.NExpr.freeVars]

theorem record_free (v : String) (cmap : ToCirc.CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (exitRecords cmap record).base.freeVars [] := by
  simp [exitRecords, FormalRV.Symbolic.NExpr.freeVars, record_step_free, hv, hr]

#verify_clean record_step_eval
#verify_clean record_step_free
#verify_clean scope_eval
#verify_clean record_eval
#verify_clean scope_free
#verify_clean record_free
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked
