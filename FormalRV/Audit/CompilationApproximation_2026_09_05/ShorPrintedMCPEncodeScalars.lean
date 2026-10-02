import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoopOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] =
      site.eval env [] + 61 * (GExpr.var "bits").eval env [] := by
  simp [finalScope, addIndex_eval, mulIndex_eval, nexpr_eval, Nat.mul_comm]

theorem record_eval (cmap : CMap) (record : GExpr) (env : VarEnv) :
    (finalRecords cmap record).base.eval env [] =
      record.eval env [] + 183 * (GExpr.var "bits").eval env [] := by
  simp only [finalRecords, nexpr_eval, Nat.sub_zero, record_scalar, Nat.mul_comm]

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] := by
  have mul_free (a b : GExpr) (ha : v ∉ a.freeVars []) (hb : v ∉ b.freeVars []) :
      v ∉ (mulIndex a b).freeVars [] := by
    unfold mulIndex
    split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]
  have hm := mul_free (.sub (.var "bits") (.lit 0)) (.lit 61)
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hv]) (by simp [FormalRV.Symbolic.NExpr.freeVars])
  unfold finalScope addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

theorem record_free (v : String) (cmap : CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords cmap record).base.freeVars [] := by
  have hstep : recordStep.freeVars [] = [] := by qppm_kernel_rfl
  simp [finalRecords, FormalRV.Symbolic.NExpr.freeVars, hv, hr, hstep]

#verify_clean scope_eval
#verify_clean record_eval
#verify_clean scope_free
#verify_clean record_free
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
