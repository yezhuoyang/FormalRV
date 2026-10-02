import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

namespace ShorMaskedInstance

theorem cell_check (op : Operands) (D off : Nat) (env : VarEnv) :
    RunCertificateProducer.check D env [] off (cell op) =
      decide (off + op.control.eval env [] < D ∧ off + op.mask.eval env [] < D ∧
        off + (targetWire op).eval env [] < D ∧
        op.control.eval env [] ≠ op.mask.eval env [] ∧
        op.control.eval env [] ≠ (targetWire op).eval env [] ∧
        op.mask.eval env [] ≠ (targetWire op).eval env []) := by
  qppm_kernel_rfl

#verify_clean cell_check
end ShorMaskedInstance

namespace ShorConstantInstance

theorem cell_check (op : Operands) (D off : Nat) (env : VarEnv) :
    RunCertificateProducer.check D env [] off (cell op) =
      decide (off + op.control.eval env [] < D ∧ off + (targetWire op).eval env [] < D ∧
        op.control.eval env [] ≠ (targetWire op).eval env []) := by
  qppm_kernel_rfl

#verify_clean cell_check
end ShorConstantInstance
end FormalRV.Audit.CompilationApproximation_2026_09_05
