import FormalRV.Examples.ScalableResourceBounds.PermutedPorts
import FormalRV.QParamSpecSys.CallMemory.BorrowedInputParts

/-! Exact source ports and segment-boundary controls for the borrowed-input proof builder.
Synthetic footprints test inference only; they do not assert execution or resource admission. -/
namespace FormalRV.Examples.ScalableResourceBounds.BorrowedInputPartsControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def sourceFootprints := PermutedPorts.raw.map
  (BorrowedInputAssembly.project PermutedPorts.program.env)

theorem actual_source_ports : [(Reg.data, 1), (.data, 0)] =
    BorrowedInputReverse.infer sourceFootprints := by borrowed_inputs_by_parts

def crossing : List BorrowedInputAssembly.Footprint := (List.range 65).map fun index ↦
  ⟨[], [(Reg.data, index)]⟩

theorem cross_two_boundaries : VerifiedResources.dataInputs 65 =
    BorrowedInputReverse.infer crossing := by borrowed_inputs_by_parts

theorem empty_input : ([] : List Lifetimes.Key) = BorrowedInputReverse.infer [] := by
  borrowed_inputs_by_parts

theorem wrong_port_refused : True := by
  fail_if_success
    have wrong : [(Reg.data, 999)] = BorrowedInputReverse.infer sourceFootprints := by
      borrowed_inputs_by_parts
  trivial

theorem missing_boundary_port_refused : True := by
  fail_if_success
    have missing : VerifiedResources.dataInputs 64 =
        BorrowedInputReverse.infer crossing := by borrowed_inputs_by_parts
  trivial

theorem dedup_crossing : VerifiedResources.dataInputs 65 =
    (VerifiedResources.dataInputs 65 ++ (VerifiedResources.dataInputs 65).reverse).eraseDups := by
  dedup_keys_by_parts

theorem dedup_empty : ([] : List Lifetimes.Key) = ([] : List Lifetimes.Key).eraseDups := by
  dedup_keys_by_parts

theorem dedup_wrong_order_refused : True := by
  fail_if_success
    have wrong : [(Reg.data, 1), (.data, 0)] =
        ([(Reg.data, 0), (.data, 1), (.data, 0)] : List Lifetimes.Key).eraseDups := by
      dedup_keys_by_parts
  trivial

#verify_clean actual_source_ports
#verify_clean cross_two_boundaries
#verify_clean empty_input
#verify_clean wrong_port_refused
#verify_clean missing_boundary_port_refused
#verify_clean dedup_crossing
#verify_clean dedup_empty
#verify_clean dedup_wrong_order_refused
end FormalRV.Examples.ScalableResourceBounds.BorrowedInputPartsControls
