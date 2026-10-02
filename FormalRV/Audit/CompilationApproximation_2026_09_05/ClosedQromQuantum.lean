import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated

/-! Discharge the quantum compilation conditions of the actual non-base QROM invocation.
The source and target pins are independently checked in ClosedQromPins. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated

open FormalRV.Shor.Program.GateLang FormalRV.QParamSpecPPM

theorem conditions (dim W : Nat) (ae : ArrEnv) (hW : 0 < W)
    (hfit : W+4+500*(W+1) < dim) :
    (generated dim W ae).draft.conditions (parameters W) := by
  qppm_solve_closed [context, parameters]

#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromGenerated
