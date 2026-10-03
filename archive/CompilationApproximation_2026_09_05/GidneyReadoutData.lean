import FormalRV.QParamSpecPPM.ProductionReflection
import FormalRV.QParamPPM.ClosedBranchScoping

/-! Reflect the actual Gidney2025 readout bodies once, independently of proof elaboration.
Keeping parser work in this data module makes subsequent proof checks reusable. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

production_unit mx from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mxDescending"
production_unit mz from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  to "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "mzDescending"

def source (xBasis : Bool) : Circ := if xBasis then mx_source.body else mz_source.body
def target (xBasis : Bool) : QParamPPMAST := if xBasis then mx_target.body else mz_target.body

open Lean Elab Command in
run_elab do
  for (nm,p) in [(`mxScoped,mx_target.body),(`mzScoped,mz_target.body)] do
    let some (out,_) := ClosedBranchScoping.inlineCallsScoped [] 128 p
      | throwError "Gidney readout scoping failed"
    let name := (← getCurrNamespace) ++ nm
    addAndCompile (.defnDecl {
      name, levelParams := [], type := mkConst ``QParamPPMAST
      value := toExpr out, hints := .abbrev, safety := .safe })
    enableRealizationsForConst name

def scopedTarget (xBasis : Bool) : QParamPPMAST := if xBasis then mxScoped else mzScoped

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction
