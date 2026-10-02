import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationStrides

/-! Expose the entry constructor before evaluating it. This lets resource proofs use
stride equations without repeatedly reducing the compiler's entire loop-footprint term. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem site_entry_syntax (dim D R M : Nat) :
    siteEntry dim D R M = .mul (.var "w") (sitePitch dim D R M) := by
  qppm_kernel_rfl

theorem site_entry_eval (dim D R M : Nat) (env : VarEnv) :
    (siteEntry dim D R M).eval env [] =
      (GExpr.var "w").eval env [] * (956 * (GExpr.var "bits").eval env [] + 63) := by
  rw [site_entry_syntax]
  simp only [nexpr_eval, site_pitch_eval]

theorem record_entry_eval (dim D R M : Nat) (env : VarEnv) :
    (recordEntry dim D R M).eval env [] =
      (GExpr.var "w").eval env [] * (2868 * (GExpr.var "bits").eval env [] + 189) := by
  simp only [recordEntry, nexpr_eval, Nat.sub_zero, Nat.zero_add, record_step_eval]

#verify_clean site_entry_syntax
#verify_clean site_entry_eval
#verify_clean record_entry_eval
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationConcrete
