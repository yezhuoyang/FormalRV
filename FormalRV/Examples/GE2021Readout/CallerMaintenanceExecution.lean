import FormalRV.Examples.GE2021Readout.CallerMaintenanceGeometry
import FormalRV.Examples.GE2021Readout.ResidentMaintenanceAt
import FormalRV.QParamSpecSys.CallExecution.ReadyPortTiming

/-! Maintenance at actual readout caller frames. Each call reuses the saved batch proof,
returns the same borrowed ports and preserves all pending caller records. -/
namespace FormalRV.Examples.GE2021Readout.CallerMaintenanceExecution
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
open CallerMaintenanceGeometry
open ActivePrefixHistory (Below)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false
attribute [local irreducible] MaintenanceIterations.operations MaintenanceExpansion.operations
  CallerSource.maintenanceOps callOps

theorem size (patch : Nat) (legal : patch < 3) :
    729*patch+(1458-729*patch)+1413 = 2871 := by omega

theorem ports (i patch : Nat) (legal : i < 3) (within : patch < 3) :
    ResidentMaintenanceAt.ports (729*patch) (1458-729*patch) (78679*i) =
      CallerPrefixInstances.outputs i := by
  have width : 729*patch+729+(1458-729*patch) = 2187 := by omega
  simp only [ResidentMaintenanceAt.ports, ResidentMaintenance.ports, width,
    List.map_append, CallerPrefixInstances.outputs, CallerPrefixInstances.resident]
  apply congrArg₂ List.append
  · simp [VerifiedResources.dataInputs, ResidentMaintenanceAt.mapping,
      RegisterOffset.frameRenaming, IdentityTransport.Renaming.ofIndices,
      LeafTemplate.qDelta, List.map_map, Function.comp_def]
  · simp only [ActiveExtractionExecution.ancillas, CallerPrefixInstances.ancillas,
      List.map_map, Function.comp_def, ResidentMaintenanceAt.mapping,
      CallerPrefixExecution.mapping, RegisterOffset.frameRenaming,
      IdentityTransport.Renaming.ofIndices, CallerPrefixNormalization.quantum,
      LeafTemplate.qDelta, (CallerPrefixInstances.coordinates i legal).2.1]

/-- A source-linked opaque call, with exact history preservation and closed new records. -/
theorem call (i patch slot : Nat) (legal : i < 3) (within : patch < 3)
    {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i)
      (start i slot) 2871 memory history)
    (older : ∀ record ∈ history.records, Below (syndrome i patch) record.key)
    (ready : ∀ record ∈ history.records, record.readyAt ≤ start i slot) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (callOps i patch slot) memory history 2871,
      ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i)
        (start i slot+9660600) 2871 result.memoryAfter result.protocolAfter ∧
      ProtocolRecordBoundary.Extension history result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+19656 ∧
      (∀ record ∈ result.protocolAfter.records, Below (syndrome i patch+19656) record.key) ∧
      (∀ record ∈ result.protocolAfter.records, record.readyAt ≤ start i slot+9660600) := by
  have entry : ReadyPortExecution.Boundary
      (ResidentMaintenanceAt.ports (729*patch) (1458-729*patch) (78679*i))
      (start i slot) (729*patch+(1458-729*patch)+1413) memory history := by
    rwa [size patch within, ports i patch legal within]
  have saved := ResidentMaintenanceAt.enter 9 (729*patch) (1458-729*patch) (78679*i)
    (ancilla i patch) (syndrome i patch) (start i slot) (by decide)
    (by unfold ancilla; omega) entry older ready
  rw [size patch within, ports i patch legal within] at saved
  obtain ⟨body, returned, extension, count, bound, deadline⟩ := saved
  refine ⟨NormalizedExecution.of_equal (normalized i patch slot) body, ?_⟩
  rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
  refine ⟨?_, extension, count, bound, ?_⟩
  · exact returned.later (by omega)
  · intro record member
    exact (deadline record member).trans (by omega)

/-- The real pair preserves its skipped clock slot; no instructions or histories are replayed. -/
theorem from_caller (i : Nat) (legal : i < 3) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i)
      (start i 0) 2871 memory history)
    (older : ∀ record ∈ history.records, Below (syndrome i 0) record.key)
    (ready : ∀ record ∈ history.records, record.readyAt ≤ start i 0) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
          (ReadoutServices.epoch i)) memory history 2871,
      ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i) (finish i) 2871
        result.memoryAfter result.protocolAfter ∧
      ProtocolRecordBoundary.Extension history result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+39312 ∧
      (∀ record ∈ result.protocolAfter.records, Below (syndrome i 3) record.key) ∧
      (∀ record ∈ result.protocolAfter.records, record.readyAt ≤ finish i) := by
  have ordered := order i legal
  have firstOld : ∀ record ∈ history.records, Below (syndrome i (first i)) record.key := by
    intro record member
    rcases older record member with other | lower
    · exact Or.inl other
    · exact Or.inr (by unfold syndrome at *; omega)
  obtain ⟨a, aReady, aExtension, aCount, aBound, aDeadline⟩ :=
    call i (first i) 0 legal ordered.1 before firstOld ready
  have secondOld : ∀ record ∈ a.protocolAfter.records,
      Below (syndrome i (second i)) record.key := by
    intro record member
    rcases aBound record member with other | lower
    · exact Or.inl other
    · exact Or.inr (by unfold syndrome at *; omega)
  obtain ⟨b, bReady, bExtension, bCount, bBound, bDeadline⟩ :=
    call i (second i) (secondSlot i) legal ordered.2.1
      (aReady.later ordered.2.2.2.1) secondOld
      (fun record member ↦ (aDeadline record member).trans ordered.2.2.2.1)
  have returned : ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i)
      (finish i) 2871 b.memoryAfter b.protocolAfter := ordered.2.2.2.2 ▸ bReady
  obtain ⟨result, finalReady, finalRecords⟩ := ReadyPortExecution.sequential a b returned
  rw [source_pair i legal]
  refine ⟨result, finalReady, ?_, ?_, ?_, ?_⟩
  · obtain ⟨added, appended, closed⟩ := aExtension.trans bExtension
    exact ⟨added, finalRecords.trans appended, closed⟩
  · rw [finalRecords]
    omega
  · intro record member
    rw [finalRecords] at member
    rcases bBound record member with other | lower
    · exact Or.inl other
    · exact Or.inr (by unfold syndrome at *; omega)
  · intro record member
    rw [finalRecords] at member
    exact ordered.2.2.2.2 ▸ bDeadline record member

#verify_clean size
#verify_clean ports
#verify_clean call
#verify_clean from_caller
end FormalRV.Examples.GE2021Readout.CallerMaintenanceExecution
