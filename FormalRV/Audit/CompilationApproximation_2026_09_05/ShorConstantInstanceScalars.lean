import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem branch_lower_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (branch cap op dim D R M off site record).lo env = R + record.eval env [] := by
  qppm_kernel_rfl

theorem branch_upper_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (branch cap op dim D R M off site record).hi env = R + (record.eval env [] + 9) := by
  change R + (PrimitiveRunAllocation.after
    ((ShorLocalCallees.context dim D R M).cfgAt off)
    ⟨record, cap.cmap⟩ (ScopedCheckedRun.merged (cell op))).base.eval env [] = _
  rw [merged_cell]
  qppm_expose_compiler_syntax
  simp [nexpr_eval, ShorLocalCallees.context, ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart]
  <;> qppm_reduce_closed_scalars <;> omega

theorem layout_pitch_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (h : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) (env : VarEnv) :
    (ToCirc.recordPitch "b" op.bits
      (ToCirc.mWidth (layout cap op dim D R M off site record h).out)).eval env [] = 9 := by
  qppm_kernel_rfl

theorem inside_eval (site : GExpr) (env : VarEnv) :
    (inside site).eval env [] = site.eval env [] + (GExpr.var "b").eval env [] * 3 := by
  simp only [inside, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    loopOrdinal, nexpr_eval]

theorem record_inside_eval (cap : Capacity) (op : Operands) (site record : GExpr)
    (env : VarEnv) :
    (recordInside cap op site record).eval env [] =
      record.eval env [] + (GExpr.var "b").eval env [] * 9 := by
  qppm_kernel_rfl

#verify_clean branch_lower_eval
#verify_clean branch_upper_eval
#verify_clean layout_pitch_eval
#verify_clean inside_eval
#verify_clean record_inside_eval
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

