import FormalRV.Examples.GE2021PreparationShared.EncoderLifetime
import FormalRV.Examples.GE2021PreparationShared.EncoderProtocol
import FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory
import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionReturn
import FormalRV.QParamSpecSys.Decode.ProtocolAssembly

/-! Check the encoder implementation once using local lifetime selections. The
caller composes its ready boundary; maintenance implementations are never opened. -/
namespace FormalRV.Examples.GE2021PreparationShared.EncoderExecution
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
abbrev inputs := EncoderLifetime.inputs
abbrev finalMemory := EncoderLifetime.finalMemory

theorem memory_run : run Input.timing env operations (initial inputs) = some finalMemory := by
  apply LifetimeSelectionReturn.returned_run (inputs := inputs) EncoderLifetime.selected
  · intro op member key _
    have facts := of_decide_eq_true (List.all_eq_true.mp no_allocations op member)
    simp only [facts.1, facts.2.1, facts.2.2,
      List.not_mem_nil, List.nil_append, not_false_eq_true, and_self]
  · simp [initial, List.map_map, Function.comp_def]
  · decide +kernel
  · exact of_decide_eq_true PreparationLoopMemory.resident_unique

abbrev protocol := EncoderProtocol.protocol

theorem memory_boundary : finalMemory.peak = 729 ∧
    finalMemory.live.map Lease.key = inputs ∧
    finalMemory.live.all (fun lease ↦ decide (lease.busyUntil ≤ 1735720)) = true ∧
    finalMemory.lastStart ≤ 1735720 := by decide +kernel

theorem protocol_boundary : protocol.final.records = [] ∧
    protocol.final.lastStart ≤ 1735720 := EncoderProtocol.boundary

#verify_clean memory_run
#verify_clean protocol
#verify_clean memory_boundary
#verify_clean protocol_boundary
end FormalRV.Examples.GE2021PreparationShared.EncoderExecution
