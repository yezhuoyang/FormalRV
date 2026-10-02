import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedConstant
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem width_same (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) :
    (certificate value dim D R M cmap off site record hv hs).width =
      (certificate (.lit 0) dim D R M [] (.lit 0) (.lit 0) (.lit 0)
        (by decide) (by decide)).width := by
  qppm_kernel_rfl

#verify_clean width_same
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedConstant
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem width_same (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) :
    (certificate value dim D R M cmap off site record hv hs).width =
      (certificate (.lit 0) dim D R M [] (.lit 0) (.lit 0) (.lit 0)
        (by decide) (by decide)).width := by
  qppm_kernel_rfl

#verify_clean width_same
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedConstant

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem width_same (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) :
    (certificate value dim D R M cmap off site record hv hs).width =
      (certificate (.lit 0) dim D R M [] (.lit 0) (.lit 0) (.lit 0)
        (by decide) (by decide)).width := by
  qppm_kernel_rfl

#verify_clean width_same
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked

