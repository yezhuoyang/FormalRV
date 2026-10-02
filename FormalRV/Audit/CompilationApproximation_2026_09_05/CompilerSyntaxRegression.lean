import FormalRV.QParamSpecPPM.CompilerSyntaxReduction
import FormalRV.Verifier.ProofGate

/-! Parameter-sensitive positive and negative controls for shared syntax reduction. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CompilerSyntaxRegression

open FormalRV.Shor.Program.GateLang

theorem parameters_remain_distinct (n m : Nat) :
    (Circ.H (.var "q")).substE [("q", .lit n)] = .H (.lit n) ∧
      (Circ.H (.var "q")).substE [("q", .lit m)] = .H (.lit m) := by
  constructor
  qppm_expose_compiler_syntax
  all_goals qppm_kernel_rfl

theorem rejects_shifted_operand (n : Nat) : True := by
  fail_if_success
    have : (Circ.H (.var "q")).substE [("q", .lit n)] = .H (.lit (n+1)) := by
      qppm_expose_compiler_syntax
      qppm_kernel_rfl
  trivial

theorem remainder_bound (W k : Nat) : 2 + (W-1-k) % W < W+4 := by
  qppm_expose_compiler_syntax
  have h := Nat.mod_le (W-1-k) W
  omega

theorem substituted_loop_bound (W k : Nat)
    (hk : k < ((GExpr.var "W").subst [("W", .lit W)]).eval [] []) : k < W := by
  qppm_expose_compiler_syntax
  exact hk

#verify_clean parameters_remain_distinct
#verify_clean rejects_shifted_operand
#verify_clean remainder_bound
#verify_clean substituted_loop_bound

end FormalRV.Audit.CompilationApproximation_2026_09_05.CompilerSyntaxRegression
