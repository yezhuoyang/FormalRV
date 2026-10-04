import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Examples.CompilerExport.CallLoopFixture

/-! The actual loop's physical, logical, and measurement-record offsets are checked separately. -/
namespace FormalRV.CompilerExportTests.GeneratedCallLoopMutations

open FormalRV.Compile
open CallLoopFixture (source target)
open FormalRV.QEC.Parametric (IdxExpr)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

-- Read the native artifact directly; no alternate compiler receipt is needed for these checks.
private def emittedBody : FormalRV.QParamQEC.Syntax.Prog :=
  match (target.body.spine[10]? : Option FormalRV.QParamQEC.Syntax.Prog) with
  | some (.forRange _ _ _ body) => body
  | _ => .skip

def args : List IdxExpr := match emittedBody with
  | .call _ actuals => actuals
  | _ => []

def rebuild (actuals : List IdxExpr) : FormalRV.QParamQEC.Syntax.File :=
  { target with
    body := .seq ((target.body.spine.take 10).foldr .seq .skip)
      (.forRange "j" (.lit 0) (.var "n") (.call "refresh" actuals)) }

def check (actuals : List IdxExpr) := ValidationTraversal.checkFile source (rebuild actuals)
  { vars := [("i", 2), ("n", 3)] }

theorem original : check args = true := by
  unfold check rebuild args emittedBody
  decide +kernel

theorem physical_reuse : check (args.set 3 (.lit 0)) = false := by
  unfold check rebuild args emittedBody
  decide +kernel

theorem logical_reuse : check (args.set 4 (.lit 0)) = false := by
  unfold check rebuild args emittedBody
  decide +kernel

theorem record_reuse : check (args.set 6 (.lit 0)) = false := by
  unfold check rebuild args emittedBody
  decide +kernel

#verify_clean original
#verify_clean physical_reuse
#verify_clean logical_reuse
#verify_clean record_reuse

end FormalRV.CompilerExportTests.GeneratedCallLoopMutations
