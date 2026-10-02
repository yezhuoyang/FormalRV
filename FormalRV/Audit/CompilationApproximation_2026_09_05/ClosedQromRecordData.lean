import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromResources
import FormalRV.QParamSpecPPM.CircuitRecordConditions

/-! Cache the record projection once. The data computation below supplies syntax only;
`view_pin` proves its equality to the actual allocator output for every placement parameter. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordSSA

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedQromResources ClosedQromGenerated

open Lean Elab Command in
run_cmd liftTermElabM do
  let some (c, _, _) := ToCirc.allocCircAt (.lit 0) (.lit 0) (.lit 0)
      (.lit 0) (.lit 0) [] ClosedQromData.cached_targetOut
    | throwError "QROM record syntax: allocation failed"
  Lean.addAndCompile (.defnDecl {
    name := (← getCurrNamespace) ++ `recordSyntax, levelParams := [],
    type := mkConst ``QParamPPMAST, value := toExpr (CircuitRecordSSA.view 0 c),
    hints := .regular 0, safety := .safe })

def recordView (dim W : Nat) (ae : ArrEnv) : QParamPPMAST :=
  CircuitRecordSSA.view (W+4+100*(W+1)) (allocation dim W ae).1

theorem view_pin (dim W : Nat) (ae : ArrEnv) : recordView dim W ae = recordSyntax := by
  unfold recordView
  qppm_expose_circuit_records
  simp only [CircuitRecordSSA.view, CircuitRecordSSA.site, ↓reduceIte]
  qppm_kernel_rfl

#verify_clean view_pin

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordSSA
