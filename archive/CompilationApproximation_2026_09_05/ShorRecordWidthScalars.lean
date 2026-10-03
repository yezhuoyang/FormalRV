import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAtOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorRecordWidthScalars
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem inPlace (dim D R M : Nat) (env : VarEnv) :
    (ShorActualInPlace.recordWidth dim D R M).eval env [] =
      (5736 * (GExpr.var "bits").eval env [] + 561) * (GExpr.var "bits").eval env [] := by
  simp only [ShorActualInPlace.recordWidth, nexpr_eval, Nat.sub_zero,
    ShorShiftedMultiplierLayout.record_scalar, ShorShiftedSwapLoop.record_scalar]
  ring

theorem encode (env : VarEnv) :
    (GExpr.mul (.sub (.var "bits") (.lit 0)) ShorMCPEncodeLoop.recordStep).eval env [] =
      183 * (GExpr.var "bits").eval env [] := by
  simp only [nexpr_eval, Nat.sub_zero, ShorMCPEncodeLoop.record_scalar]
  omega

theorem mcpCopy (env : VarEnv) :
    (ShorMCPControlCopy.scope (.lit 0)).records.eval env [] = 9 := by qppm_kernel_rfl

theorem cellCopy (env : VarEnv) :
    (ShorCellControlCopy.scope (.lit 0)).records.eval env [] = 9 := by qppm_kernel_rfl

#verify_clean inPlace
#verify_clean encode
#verify_clean mcpCopy
#verify_clean cellCopy
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorRecordWidthScalars
