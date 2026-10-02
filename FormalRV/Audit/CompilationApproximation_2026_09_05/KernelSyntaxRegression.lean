import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.KernelSyntaxRegression

theorem kernel_local_let (n : Nat) : n + 1 = n + 1 := by
  let m := n + 1
  have h : m = n + 1 := by qppm_kernel_rfl
  exact h

theorem kernel_dependent_let (n : Nat) : (0 : Nat) = 0 := by
  let p : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have h : p.val = 0 := by qppm_kernel_rfl
  exact h

#verify_clean kernel_local_let
#verify_clean kernel_dependent_let

end FormalRV.Audit.CompilationApproximation_2026_09_05.KernelSyntaxRegression
