import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem final_scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] =
      site.eval env [] + 206 * (GExpr.var "bits").eval env [] := by
  simp only [finalScope, ShorShiftedCarry.exitScope, ScopedCalls.addIndex_eval,
    ScopedCalls.mulIndex_eval, nexpr_eval, next_eval]
  omega

theorem final_record_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (finalRecords dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 618 * (GExpr.var "bits").eval env [] := by
  simp only [finalRecords, ShorShiftedCarry.exitRecords, nexpr_eval,
    ShorShiftedCarry.record_step_eval, record_eval]
  omega

private theorem add_free (v : String) (a b : GExpr)
    (ha : v ∉ a.freeVars []) (hb : v ∉ b.freeVars []) :
    v ∉ (ScopedCalls.addIndex a b).freeVars [] := by
  unfold ScopedCalls.addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

theorem final_scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] := by
  apply add_free
  · apply add_free _ _ _ hs
    simp [ScopedCalls.mulIndex, FormalRV.Symbolic.NExpr.freeVars, hv]
  · simp [ScopedCalls.mulIndex, FormalRV.Symbolic.NExpr.freeVars, hv]

theorem final_record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap off record).base.freeVars [] := by
  have hf : (ShorShiftedForwardCarry.recordStep .maj dim D R M cmap off record).freeVars [] =
      [] := by qppm_kernel_rfl
  have hd : (ShorShiftedCarry.recordStep .uma dim D R M cmap off
      (ShorShiftedForwardCarry.exitRecords .maj dim D R M cmap off record).base).freeVars [] =
      [] := by qppm_kernel_rfl
  simp only [finalRecords, ShorShiftedCarry.exitRecords, FormalRV.Symbolic.NExpr.freeVars, hd]
  simp [ShorShiftedForwardCarry.exitRecords, FormalRV.Symbolic.NExpr.freeVars, hf, hv, hr]

#verify_clean final_scope_eval
#verify_clean final_record_eval
#verify_clean final_scope_free
#verify_clean final_record_free
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdder
