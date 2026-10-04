import FormalRV.QParamSpecPPM.Surface.ScopedFromQppm

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.DJ.ScopedArtifact

open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM FormalRV.Shor.Program.GateLang

qppm_scoped_def body from "FormalRV/Examples/DJ/DJ.qppm" at_depth 1024

def pieces : QParamPPMAST → List QParamPPMAST
  | .app a b => pieces a ++ pieces b
  | p => [p]

def firstLayer : QParamPPMAST := (pieces body)[0]'(by decide)
def beforeOracle : QParamPPMAST := .seqAll ((pieces body).take 17)
def oracleBody : QParamPPMAST := (pieces body)[17]'(by decide)
def finalLayer : QParamPPMAST := (pieces body)[18]'(by decide)
def readout : QParamPPMAST := (pieces body)[19]'(by decide)
def oracleCell : QParamPPMAST := match oracleBody with
  | .forRange _ _ _ b => b
  | _ => .nop
def oracleBranch : QParamPPMAST := match oracleCell with
  | .ite _ yes _ => yes
  | _ => .nop
def oracleGuard : GPred := match oracleCell with
  | .ite c _ _ => c
  | _ => .isZero (.lit 0)

theorem program_pieces : body = .seqAll
    ((pieces body).take 17 ++ [oracleBody, finalLayer, readout]) := by decide

theorem oracle_shape : oracleBody = .forRange "i" (.lit 0) (.var "n") oracleCell := by decide

theorem oracle_cell_shape : oracleCell = .ite oracleGuard oracleBranch .nop := by decide

/-- The private ancilla scopes are assigned by the actual adapter, on the actual file. -/
theorem compilation_pin : inlineCallsScoped body.file.gadgets 1024 body.file.prog =
    some (body, body.ancWidth) := by decide

/-- All branch reservations are included. No circuit parameter is evaluated at zero. -/
theorem ancilla_width (env : VarEnv) (ae : ArrEnv) :
    body.ancWidth.eval env ae = 9 * (GExpr.var "n").eval env ae + 3 := by
  simp [body.ancWidth, nexpr_eval]
  omega

theorem record_width (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth body).eval env ae = 27 * (GExpr.var "n").eval env ae + 9 := by
  simp [body, ToCirc.mWidth, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  omega

end FormalRV.Examples.DJ.ScopedArtifact
