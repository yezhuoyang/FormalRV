import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopy

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem width_same (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).width =
      (certificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)).width := by
  qppm_kernel_rfl

#verify_clean width_same
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareCopy

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem width_same (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).width =
      (certificate dim D R M [] (.lit 0) (.lit 0) (.lit 0)).width := by
  qppm_kernel_rfl

#verify_clean width_same
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopy

