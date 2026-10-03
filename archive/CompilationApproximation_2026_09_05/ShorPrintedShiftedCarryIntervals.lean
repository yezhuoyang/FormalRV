import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)

theorem lower (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate kind dim D R M cmap off site record).packet.lo env =
      R + record.eval env [] := by
  cases kind <;> rfl

theorem upper (kind : Kind) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate kind dim D R M cmap off site record).packet.hi env =
      R + record.eval env [] + 309 := by
  cases kind <;> qppm_kernel_rfl

#verify_clean lower
#verify_clean upper
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarry
