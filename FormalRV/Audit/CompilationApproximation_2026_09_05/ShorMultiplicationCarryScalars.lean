import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarryLoops

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)

theorem inside_eval (site : GExpr) (env : VarEnv) :
    (inside site).eval env [] = site.eval env [] + (GExpr.var "k").eval env [] * 103 := by
  simp only [inside, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval, nexpr_eval]

theorem ascending_inside_eval (site : GExpr) (env : VarEnv) :
    (ascendingInside site).eval env [] =
      site.eval env [] + (GExpr.var "k").eval env [] * 103 := by
  simp only [ascendingInside, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    loopOrdinal, nexpr_eval]

theorem record_inside_eval (cap : Capacity) (kind : Kind)
    (length site record : GExpr) (env : VarEnv) :
    (recordInside cap kind length site record).eval env [] =
      record.eval env [] + (GExpr.var "k").eval env [] * 309 := by
  cases kind <;> qppm_kernel_rfl

theorem ascending_record_eval (cap : Capacity) (length site record : GExpr) (env : VarEnv) :
    (ascendingRecord cap length site record).eval env [] =
      record.eval env [] + (GExpr.var "k").eval env [] * 309 := by
  simp only [ascendingRecord, nexpr_eval, Nat.sub_zero]
  qppm_kernel_rfl

theorem ascending_layout_pitch_eval (cap : Capacity) (dim D R M : Nat)
    (off length site record bound : GExpr)
    (h : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) (env : VarEnv) :
    (ToCirc.recordPitch "k" bound
      (ToCirc.mWidth (ascendingLayout cap dim D R M off length site record h).out)).eval
      env [] = 309 := by
  qppm_kernel_rfl

theorem down_layout_pitch_eval (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record bound : GExpr)
    (h : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) (env : VarEnv) :
    (ToCirc.recordPitch "k" bound
      (ToCirc.mWidth (downLayout cap kind dim D R M off length site record h).out)).eval
      env [] = 309 := by
  cases kind <;> qppm_kernel_rfl

theorem preparation_count (kind : Kind) :
    ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (body kind)) = 103 := by
  cases kind <;> qppm_kernel_rfl

#verify_clean preparation_count
#verify_clean inside_eval
#verify_clean ascending_inside_eval
#verify_clean record_inside_eval
#verify_clean ascending_record_eval
#verify_clean ascending_layout_pitch_eval
#verify_clean down_layout_pitch_eval
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

