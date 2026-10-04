import FormalRV.QParamSpecPPM.Surface.ScopedFromQppm

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.Grover.ScopedArtifact

open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM FormalRV.Shor.Program.GateLang

qppm_scoped_def body from "FormalRV/Examples/Grover/Grover.qppm" at_depth 1024

theorem compilation_pin : inlineCallsScoped body.file.gadgets 1024 body.file.prog =
    some (body, body.ancWidth) := by decide

/-- The extra n=2 branch is reserved too; the subtraction is natural-number monus. -/
theorem ancilla_width (env : VarEnv) (ae : ArrEnv) :
    body.ancWidth.eval env ae =
      3 * (GExpr.var "n").eval env ae + (GExpr.var "k").eval env ae *
        (6 * (GExpr.var "n").eval env ae +
          84 * ((GExpr.var "n").eval env ae - 3) + 96) := by
  simp only [body.ancWidth, nexpr_eval, Nat.sub_zero, Nat.sub_sub]
  ring

theorem record_width (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth body).eval env ae = 3 * body.ancWidth.eval env ae := by
  simp [body, body.ancWidth, ToCirc.mWidth, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval,
    Nat.sub_zero, Nat.sub_sub]
  ring

end FormalRV.Examples.Grover.ScopedArtifact
