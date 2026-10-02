import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopy

set_option autoImplicit false
set_option maxRecDepth 1000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem width_formula (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).width = (scope (.lit 0)).records := by
  qppm_kernel_rfl

theorem width_fresh : (scope (.lit 0)).records.freeVars [] = [] := by qppm_kernel_rfl

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).packet.isExact = true := by qppm_kernel_rfl

#verify_clean width_formula
#verify_clean width_fresh
#verify_clean isExact
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopy
