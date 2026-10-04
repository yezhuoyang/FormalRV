import FormalRV.Examples.GE2021Round.LeafInput
import FormalRV.QParamSpecSys.SourceChecks.KernelCompletion
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveSourceOwnership

/-! Saved phase of the canonical certificate for the fixed distance-27 extraction leaf.
The source call remains intact. This local unit is not the complete paper program. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
sys_contract_text boundary_source_text from "FormalRV/Examples/GE2021Round/round.sysprog"

theorem phase_2_input_bound : resource_source_text = boundary_source_text := by rfl
#verify_clean phase_2_input_bound

noncomputable def source_completion :
    SourceCompletion.Certificate timing specFields program budget.runtimeNs where
  fuel := traversal_fuel
  accepted := by completion_by_kernel

#verify_clean source_completion
run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-boundaries-stage.txt" "completion proof checked; building ownership"

/- The leaf's saved expansion discharges its internal primitive ownership once. Only the
opaque call and the following decoder are compared in this caller's exclusion check. -/
def source_ownership : SourceOwnership.Certificate timing program where
  regions := [SourceOwnership.callRegion program.witness [] 0 ⟨.lit 0, .ns⟩
    LeafInput.gadget [.lit 0, .lit 0, .lit 0] LeafInput.leafOps,
    SourceOwnership.primitive timing program.witness [] 0 LeafInput.decoder]
  source := .seq (PrimitiveSourceOwnership.call_exposed (by rfl)
    (.call (by rfl) (by rfl) (by rfl) LeafInput.source) LeafInput.plain) .op
  safe := by decide +kernel

#verify_clean source_ownership

end FormalRV.Examples.GE2021Round.Resource
