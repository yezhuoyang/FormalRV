import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceArguments

set_option autoImplicit false
set_option maxRecDepth 1000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def loopTarget : QParamPPMAST :=
  (match ShorCompileStages.resolved with
    | .app _ (.app body _) => some body
    | _ => none).get (by qppm_kernel_rfl)

def target : QParamPPMAST :=
  (match loopTarget with
    | .forRange _ _ _ body => some body
    | _ => none).get (by qppm_kernel_rfl)

def beforeTarget : QParamPPMAST :=
  (match target with
    | .app (.app before _) _ => some before
    | _ => none).get (by qppm_kernel_rfl)

def afterTarget : QParamPPMAST :=
  (match target with
    | .app _ after => some after
    | _ => none).get (by qppm_kernel_rfl)

private def firstPrep : QParamPPMAST → Option GExpr
  | .prepMagic _ e => some e
  | .app a b => (firstPrep a).orElse (fun _ ↦ firstPrep b)
  | _ => none

private def emittedBase (body : QParamPPMAST) : Option GExpr := do
  match ← firstPrep body with
  | .add base (.lit 0) => some base
  | _ => none

def beforeBase : GExpr := (emittedBase beforeTarget).get (by qppm_kernel_rfl)
def afterBase : GExpr := (emittedBase afterTarget).get (by qppm_kernel_rfl)

def args : List GExpr :=
  [.var "bits", .var "N", ShorStatements.tripConst "a", ShorStatements.tripConst "ainv",
    ShorMCPEncodeLeaf.control, ShorMCPEncodeLeaf.scratch]

theorem before_pin : beforeTarget =
    (rotsToPPMFrom beforeBase (ScopedCheckedRun.merged ShorCellControlCopy.source)).1 := by
  qppm_kernel_rfl

theorem after_pin : afterTarget =
    (rotsToPPMFrom afterBase (ScopedCheckedRun.merged ShorCellControlCopy.source)).1 := by
  qppm_kernel_rfl

theorem target_pin : target = .app (.app beforeTarget
    (.embed (.var "m") (.call "!ctl!modMulMCP" args MapExpr.idM))) afterTarget := by
  qppm_kernel_rfl

theorem loop_pin : loopTarget = .forRange "j" (.lit 0) (.var "m") target := by
  qppm_kernel_rfl

#verify_clean before_pin
#verify_clean after_pin
#verify_clean target_pin
#verify_clean loop_pin
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
