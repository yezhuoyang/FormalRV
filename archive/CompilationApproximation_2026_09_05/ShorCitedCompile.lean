import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompileStages
import FormalRV.QParamSpecPPM.CitedCompile
import FormalRV.QParamSpecPPM.KernelSyntax

/-! The real ctrl-eliminated Shor body passes the call-preserving compiler stage. This is
syntax provenance only: no whole-program draft, layout, execution or specification is claimed.
In particular `!ctl!modMulMCP` remains a call whose callee certificate is still required. -/

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCitedCompile

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shProgCtrlFree)

def compiled : CitedCompile.At Synthesis.truncate shProgCtrlFree :=
  (CitedCompile.compile Synthesis.truncate shProgCtrlFree).get (by qppm_kernel_rfl)

def nodes : QParamPPMAST → Nat
  | .app a b | .ite _ a b => 1 + nodes a + nodes b
  | .cond _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => 1 + nodes b
  | _ => 1

def calls : QParamPPMAST → List String
  | .call name _ _ => [name]
  | .app a b | .ite _ a b => calls a ++ calls b
  | .cond _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => calls b
  | _ => []

theorem agrees_with_resolved_stage : compiled.resolved = ShorCompileStages.resolved := by
  qppm_kernel_rfl

theorem retains_four_calls :
    calls compiled.resolved = ["nparH", "!ctl!modMulMCP", "qftInv", "measurePhase"] := by
  qppm_kernel_rfl

theorem retained_nodes : nodes compiled.resolved = 89 := by
  qppm_kernel_rfl

#verify_clean agrees_with_resolved_stage
#verify_clean retains_four_calls
#verify_clean retained_nodes

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCitedCompile
