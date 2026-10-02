import FormalRV.Examples.GE2021Readout.Input
import FormalRV.Examples.GE2021Round.Input

/-! The looped readout contains the exact extraction implementation whose local resource
proof is saved in GE2021Round. Equality includes formals, widths, span and the complete body;
the readout's broader resource clauses remain separate caller obligations. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionLink
open FormalRV.System.SysProg QParamSpecSys Input
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem machine : machineFields = GE2021Round.Resource.machineFields := by rfl
theorem timing : Input.timing = GE2021Round.Resource.timing := by rfl
theorem supply : Input.supply = GE2021Round.Resource.supply := by rfl
def originalExtraction := (GE2021Round.Resource.program.gadgets.find?
  (fun gadget ↦ gadget.name == "surfaceRound")).get (by rfl)

theorem implementation : extraction = originalExtraction := by rfl

#verify_clean machine
#verify_clean timing
#verify_clean supply
#verify_clean implementation
end FormalRV.Examples.GE2021Readout.ExtractionLink
