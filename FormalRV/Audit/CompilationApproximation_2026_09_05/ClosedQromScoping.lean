import FormalRV.QParamPPM.ClosedBranchScoping
import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromClients

/-! Kernel scoping checks on actual saved QROM base cases. Width, placement, loop binders,
and tables remain symbolic. These establish scope admission, not quantum correctness. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromScoping

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open RecursiveQromClients

def invocation (g : PPMGadget) (depth : Nat) : QParamPPMAST :=
  .call g.name (g.params.map (fun p ↦ if p == "d" then .lit depth else .var p)) MapExpr.idM

theorem lookup_base :
    (ClosedBranchScoping.inlineCallsScoped lookup.file.gadgets 32
      (invocation lookup.gadget 0)).isSome = true := by decide

theorem example_base :
    (ClosedBranchScoping.inlineCallsScoped exampleLookup.file.gadgets 32
      (invocation exampleLookup.gadget 0)).isSome = true := by decide

theorem cain_base :
    (ClosedBranchScoping.inlineCallsScoped cain.file.gadgets 32
      (invocation cain.gadget 0)).isSome = true := by decide

#verify_clean lookup_base
#verify_clean example_base
#verify_clean cain_base

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromScoping
