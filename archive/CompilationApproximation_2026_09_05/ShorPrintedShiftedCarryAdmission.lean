import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry

/-! Printing the carry leaf reuses precisely the existing admission predicate. The target
body is separately certified in the printed gadget environment; no semantic premise is added. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)

theorem conditions_eq (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    (certificate kind dim D R M cmap off site record).packet.conditions =
      (ShorShiftedCarry.certificate kind dim D R M cmap off site record).packet.conditions := by
  cases kind <;> qppm_kernel_rfl

theorem physical_admission (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hk : (GExpr.var "k").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 103 ≤ R)
    (hrec : R + record.eval env [] + 309 ≤ M) (hfit : M < dim) :
    (certificate kind dim D R M cmap off site record).packet.conditions env := by
  rw [conditions_eq]
  exact ShorShiftedCarry.physical_admission kind dim D R M cmap off site record env
    hk hdata hanc hrec hfit

theorem full_bounds (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate kind dim D R M cmap off site record).packet.bounds env =
      ScopedProductionCore.Bounds.exact := by
  cases kind <;> qppm_kernel_rfl

#verify_clean conditions_eq
#verify_clean physical_admission
#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
