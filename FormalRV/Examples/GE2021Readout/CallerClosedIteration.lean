import FormalRV.Examples.GE2021Readout.CallerFinalizationLifetime
import FormalRV.Examples.GE2021Readout.CallerFinalizationProtocol

/-! Close a complete readout iteration at its actual caller addresses. The prefix,
maintenance and cleanup proofs are composed through their interfaces, without expanding
the extraction loops. The entire incoming memory and record history are retained. -/
namespace FormalRV.Examples.GE2021Readout.CallerClosedIteration
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
open CallerFinalizationGeometry
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem source_pair (i : Nat) : ReadoutAssembly.iterationOps Input.program.witness
    (ReadoutServices.locals i) (ReadoutServices.epoch i) =
      CallerMaintenanceChain.operations i ++ CallerFinalization.operations Input.program.witness
        (ReadoutServices.locals i) (ReadoutServices.epoch i) := by
  simp only [ReadoutAssembly.iterationOps, CallerMaintenanceChain.operations,
    CallerPrefixNormalization.operations, List.append_assoc]

theorem from_caller (i : Nat) (legal : i < 3) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary CallerPrefixInstances.resident
      (ReadoutServices.epoch i) 2871 memory history)
    (fresh : CallerPrefixExecution.Fresh (CallerPrefixInstances.values i) history)
    (older : ∀ record ∈ history.records,
      ActivePrefixHistory.Below (CallerMaintenanceGeometry.syndrome i 0) record.key)
    (ready : ∀ record ∈ history.records, record.readyAt ≤ ReadoutServices.epoch i)
    (complete : Protocol.complete history = true)
    (bounded : ∀ record ∈ history.records, record.key.1 = .c → record.key.2 < output i) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (ReadoutAssembly.iterationOps Input.program.witness (ReadoutServices.locals i)
          (ReadoutServices.epoch i)) memory history 2871,
      ReadyPortExecution.Boundary CallerPrefixInstances.resident (endAt i) 2871
        result.memoryAfter result.protocolAfter ∧
      VerifiedResources.closed result.memoryAfter = true ∧
      Protocol.complete result.protocolAfter = true ∧
      (∀ record ∈ result.protocolAfter.records, record.readyAt ≤ endAt i) := by
  obtain ⟨prior, boundary, _, _, deadline, returns⟩ :=
    CallerMaintenanceChain.from_caller i legal before fresh older ready
  have cBound := CallerRecordBounds.preserved i legal prior.protocol bounded
  obtain ⟨memoryAfter, ran, ports, peak, _, memoryReady, memoryClock⟩ :=
    CallerFinalizationLifetime.enter i legal boundary
  have protocol := CallerFinalizationProtocol.run i legal returns complete deadline
    boundary.ready.protocolClock cBound
  let physical : ExecutionComposition.Certificate Input.timing program.env
      (CallerFinalizationGeometry.physical i) prior.memoryAfter prior.protocolAfter 2871 :=
    ⟨memoryAfter, CallerFinalizationProtocol.final i prior.protocolAfter, ran, protocol.1, peak⟩
  let source := NormalizedExecution.of_equal (normalized i legal) physical
  have sourceReady : ReadyPortExecution.Boundary CallerPrefixInstances.resident (endAt i) 2871
      source.memoryAfter source.protocolAfter := by
    rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
    refine ⟨⟨rfl, memoryReady, memoryClock, ?_, peak, ?_⟩, ports⟩
    · simpa only [List.length_map] using Lifetimes.run_live_le_peak
        (by simpa only [List.length_map] using boundary.ready.sane) ran
    · exact Nat.le_refl _
  obtain ⟨result, finalReady, finalRecords⟩ :=
    ReadyPortExecution.sequential prior source sourceReady
  rw [source_pair i]
  refine ⟨result, finalReady, ?_, ?_, ?_⟩
  · apply ReadyReleaseExecution.closed finalReady.ports
    intro key member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  · unfold Protocol.complete
    rw [finalRecords, NormalizedExecution.protocol_after]
    exact protocol.2
  · rw [finalRecords, NormalizedExecution.protocol_after]
    exact (ProtocolRecordBoundary.deadline protocol.1
      (fun record member ↦ (deadline record member).trans (by unfold endAt; omega))
      (boundary.ready.protocolClock.trans (by unfold endAt; omega))
      (completion i legal).le).1

theorem inhabited (i : Nat) (legal : i < 3) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (ReadoutAssembly.iterationOps Input.program.witness (ReadoutServices.locals i)
          (ReadoutServices.epoch i)) (initial CallerPrefixInstances.resident)
        (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary CallerPrefixInstances.resident (endAt i) 2871
        result.memoryAfter result.protocolAfter ∧
      VerifiedResources.closed result.memoryAfter = true ∧
      Protocol.complete result.protocolAfter = true := by
  have room : CallerPrefixInstances.resident.length ≤ 2871 := by
    simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs]
  have initialReady := ReadyPortExecution.Boundary.of_ready
    (ClosedExecutionEpoch.initial_boundary CallerPrefixInstances.resident 2871 room).readyOnly
  have entry := initialReady.later (Nat.zero_le (ReadoutServices.epoch i))
  obtain ⟨result, returned, closed, complete, _⟩ := from_caller i legal entry
    (by intro record member; simp [Protocol.initial] at member)
    (by intro record member; simp [Protocol.initial] at member)
    (by intro record member; simp [Protocol.initial] at member) rfl
    (by intro record member; simp [Protocol.initial] at member)
  exact ⟨result, returned, closed, complete⟩

#verify_clean source_pair
#verify_clean from_caller
#verify_clean inhabited
end FormalRV.Examples.GE2021Readout.CallerClosedIteration
