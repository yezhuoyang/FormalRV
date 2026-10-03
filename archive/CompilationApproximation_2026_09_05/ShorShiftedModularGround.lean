import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalCallees

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularGround
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem addition (dim D R M : Nat) (args : List GExpr) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 29
      (.call "!ctl!condAdd" args MapExpr.idM) = true := by
  qppm_kernel_rfl

#verify_clean addition

theorem comparison (dim D R M : Nat) (args : List GExpr) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 31
      (.call "!ctl!compareConst" args MapExpr.idM) = true := by
  qppm_kernel_rfl

#verify_clean comparison

theorem subtraction (dim D R M : Nat) (args : List GExpr) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 30
      (.call "!ctl!condSub" args MapExpr.idM) = true := by
  qppm_kernel_rfl

#verify_clean subtraction

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularGround
