import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)

theorem scope_scalar (site : GExpr) (env : VarEnv) :
    (exitScope site).next.eval env [] =
      site.eval env [] + 103 * (GExpr.var "bits").eval env [] := by
  simp [exitScope, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    nexpr_eval, Nat.mul_comm]

theorem record_scalar (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (exitRecords kind dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  simp only [exitRecords, nexpr_eval, record_step_eval, Nat.sub_zero, Nat.mul_comm]

theorem scope_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (exitScope site).next.freeVars [] := by
  unfold exitScope ScopedCalls.addIndex
  split <;> simp_all [ScopedCalls.mulIndex, FormalRV.Symbolic.NExpr.freeVars]

theorem record_fresh (kind : Kind) (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (exitRecords kind dim D R M cmap off record).base.freeVars [] := by
  have hf : (recordStep kind dim D R M cmap off record).freeVars [] = [] := by
    cases kind <;> qppm_kernel_rfl
  simp [exitRecords, FormalRV.Symbolic.NExpr.freeVars, hr, hv, hf]

#verify_clean scope_scalar
#verify_clean record_scalar
#verify_clean scope_fresh
#verify_clean record_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedForwardCarry
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)

theorem scope_scalar (site : GExpr) (env : VarEnv) :
    (exitScope site).next.eval env [] =
      site.eval env [] + 103 * (GExpr.var "bits").eval env [] := by
  simp [exitScope, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    nexpr_eval, Nat.mul_comm]

theorem record_scalar (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (exitRecords kind dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  simp only [exitRecords, nexpr_eval, record_step_eval, Nat.sub_zero, Nat.mul_comm]

theorem scope_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (exitScope site).next.freeVars [] := by
  unfold exitScope ScopedCalls.addIndex
  split <;> simp_all [ScopedCalls.mulIndex, FormalRV.Symbolic.NExpr.freeVars]

theorem record_fresh (kind : Kind) (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (exitRecords kind dim D R M cmap off record).base.freeVars [] := by
  have hf : (recordStep kind dim D R M cmap off record).freeVars [] = [] := by
    cases kind <;> qppm_kernel_rfl
  simp [exitRecords, FormalRV.Symbolic.NExpr.freeVars, hr, hv, hf]

#verify_clean scope_scalar
#verify_clean record_scalar
#verify_clean scope_fresh
#verify_clean record_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarry
