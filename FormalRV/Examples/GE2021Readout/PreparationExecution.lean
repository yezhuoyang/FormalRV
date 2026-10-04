import FormalRV.Examples.GE2021Readout.PreparationNormalization
import FormalRV.QParamSpecSys.CallExecution.ReadyOutputExecution

/-! The compiled preparation actually produces the surgery call's 55 live ancillas.
Its saved nine-instruction implementation is reused at an arbitrary caller epoch;
the 27-round surgery proof then consumes the exact returned ledger and record history. -/
namespace FormalRV.Examples.GE2021Readout.PreparationExecution
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes ClosedExecutionEpoch
open PreparationSource
open SurgerySource (env bindings)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option Elab.async false

def inputs := VerifiedResources.dataInputs 27
sys_ledger finalMemory := run Input.timing env localOps (initial inputs)

theorem memory_run : run Input.timing env localOps (initial inputs) = some finalMemory := by
  decide +kernel

def finalProtocol : ProtocolAssembly.Execution Input.timing env localOps
    (Protocol.initial []) := by protocol_run_by_parts

def saved : ExecutionComposition.Certificate Input.timing env localOps
    (initial inputs) (Protocol.initial []) 82 where
  memoryAfter := finalMemory
  protocolAfter := finalProtocol.final
  lifetime := memory_run
  protocol := finalProtocol.run
  peakBound := by decide +kernel

theorem returns : ReadyBoundary SurgeryLeaf.inputs 3240 82
    saved.memoryAfter saved.protocolAfter := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    saved.peakBound, by decide +kernel⟩
  have checked : finalMemory.live.all (fun lease ↦ decide (lease.busyUntil ≤ 3240)) =
      true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem no_records : saved.protocolAfter.records = [] := by rfl
theorem no_traffic : ∀ operation ∈ localOps, ProtocolFraming.traffic env operation = [] := by
  intro operation member
  simp only [localOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | member
  · rfl
  · rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    rfl

theorem capacity : MachineContract.check Input.timing env Input.supply 82 localOps = true := by
  decide +kernel

theorem supplied : ParameterScope.Supplies PreparationSource.scope ([] ++ bindings 0) := by
  intro name known
  have choices : "rv_pabase" = name ∨ "i" = name ∨ "dataBlocks" = name := by
    simpa [PreparationSource.scope, ParameterScope.names, bound] using known
  rcases choices with rfl | rfl | rfl <;> decide +kernel

/-- Caller history survives preparation unchanged; no new classical record is produced. -/
theorem from_ready (epoch : Nat) (memory : Ledger) (protocol : Protocol.State)
    (before : ReadyBoundary inputs epoch 82 memory protocol) :
    Expands Input.program.gadgets (bindings 0) [] [] epoch preparation
      (PreparationSource.operations (bindings 0) [] epoch) ∧
    ∃ result : ExecutionComposition.Certificate Input.timing env
        (PreparationSource.operations (bindings 0) [] epoch) memory protocol 82,
      ReadyBoundary SurgeryLeaf.inputs (epoch + 3240) 82
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records = protocol.records := by
  refine ⟨PreparationSource.source _ _ _ _ supplied, ?_⟩
  obtain ⟨ran, ready, output⟩ := ReadyOutputExecution.enter saved returns
    (by simp [localOps]) epoch before (by
      intro operation member record _
      rw [no_traffic operation member]
      simp)
  let result := NormalizedExecution.of_equal (PreparationSource.normalized epoch) ran
  refine ⟨result, ?_, ?_⟩
  · dsimp only [result]
    rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
    simpa only [Nat.add_comm 3240 epoch] using ready
  · dsimp only [result]
    rw [NormalizedExecution.protocol_after, output]
    change protocol.records ++ (ClockTranslation.protocol epoch saved.protocolAfter).records = _
    simp only [ClockTranslation.protocol, no_records, List.map_nil, List.append_nil]

#verify_clean memory_run
#verify_clean finalProtocol
#verify_clean saved
#verify_clean returns
#verify_clean no_records
#verify_clean no_traffic
#verify_clean capacity
#verify_clean supplied
#verify_clean from_ready
end FormalRV.Examples.GE2021Readout.PreparationExecution
