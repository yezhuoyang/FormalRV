import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceScalars

/-! Preparation cells have a constant record stride, independently of the loop-bound
expression. Keeping the bound explicit lets simplification match an already-expanded bound. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

namespace ShorMaskedInstance

theorem layout_pitch_at (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record bound : GExpr)
    (h : loopLayoutOK "b" (.lit 0) site (.lit 21) = true) (env : VarEnv) :
    (ToCirc.recordPitch "b" bound
      (ToCirc.mWidth (layout cap op dim D R M off site record h).out)).eval env [] = 63 := by
  qppm_kernel_rfl

#verify_clean layout_pitch_at
end ShorMaskedInstance

namespace ShorConstantInstance

theorem layout_pitch_at (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record bound : GExpr)
    (h : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) (env : VarEnv) :
    (ToCirc.recordPitch "b" bound
      (ToCirc.mWidth (layout cap op dim D R M off site record h).out)).eval env [] = 9 := by
  qppm_kernel_rfl

#verify_clean layout_pitch_at
end ShorConstantInstance
end FormalRV.Audit.CompilationApproximation_2026_09_05
