import FormalRV.Examples.GE2021Readout.CallerMaintenanceExecution

/-! Connect the actual prefix to both maintenance calls using only their proved interfaces.
The returned record decomposition separates old history, pending prefix records, and closed
maintenance records. It is suitable for final decoding without reopening either child. -/
namespace FormalRV.Examples.GE2021Readout.CallerMaintenanceChain
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource Lifetimes
open CallerMaintenanceGeometry
open ActivePrefixHistory (Below)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def keys (i : Nat) := PrefixRecordInterface.keys.map
  (CallerPrefixExecution.mapping (CallerPrefixInstances.values i)).classical

def operations (i : Nat) :=
  CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) ++
  CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i)

theorem prefix_completion (i : Nat) : TextResourceAudit.completionNs Input.timing program.env
    (CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) ≤ start i 0 := by
  have supplied := ReadoutLower.root_iteration_scope i
  have a := ReadoutCompletion.preparation Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) (SourceLoopFamily.restrict supplied (by
      intro name member
      simp only [PreparationSource.scope, CallerSource.scope, List.mem_cons] at member ⊢
      tauto))
  have b := ReadoutCompletion.surgery Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i)
  have c := ReadoutCompletion.active Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i)
  simp only [CallerPrefixNormalization.operations, OperationListFold.completion_append,
    start, Nat.zero_mul, Nat.add_zero]
  exact max_le (a.trans (by omega)) (max_le (b.trans (by omega)) c)

theorem keys_below (i : Nat) (legal : i < 3) :
    ∀ key ∈ keys i, Below (syndrome i 0) key := by
  intro key member
  obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp present with classical | extracted
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp classical
    left
    change CReg.c ≠ CReg.syndrome
    decide
  · obtain ⟨j, bound, rfl⟩ := List.mem_map.mp extracted
    right
    change j + ActiveExtractionSource.syndrome (CallerPrefixInstances.values i) < _
    rw [(CallerPrefixInstances.coordinates i legal).2.2.2]
    have small := List.mem_range.mp bound
    unfold syndrome
    omega

/-- Compose local contracts while carrying the caller's exact prior ledger and history. -/
theorem from_caller (i : Nat) (legal : i < 3) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary CallerPrefixInstances.resident
      (ReadoutServices.epoch i) 2871 memory history)
    (fresh : CallerPrefixExecution.Fresh (CallerPrefixInstances.values i) history)
    (older : ∀ record ∈ history.records, Below (syndrome i 0) record.key)
    (ready : ∀ record ∈ history.records, record.readyAt ≤ ReadoutServices.epoch i) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (operations i) memory history 2871,
      ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i) (finish i) 2871
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+59022 ∧
      (∀ record ∈ result.protocolAfter.records, Below (syndrome i 3) record.key) ∧
      (∀ record ∈ result.protocolAfter.records, record.readyAt ≤ finish i) ∧
      ∃ pending closed, result.protocolAfter.records = history.records ++ pending ++ closed ∧
        (pending.map Protocol.Record.key).Perm (keys i) ∧
        ∀ record ∈ closed, ProtocolRecordBoundary.Closed record := by
  obtain ⟨a, aReady, aCount, pending, aRecords, aKeys⟩ :=
    CallerPrefixInstances.from_caller i legal before fresh
  have aOld : ∀ record ∈ a.protocolAfter.records, Below (syndrome i 0) record.key := by
    intro record member
    rw [aRecords] at member
    rcases List.mem_append.mp member with old | added
    · exact older record old
    · exact keys_below i legal record.key
        (aKeys.mem_iff.mp (List.mem_map.mpr ⟨record, added, rfl⟩))
  have later : ReadoutServices.epoch i ≤ start i 0 := by unfold start; omega
  have aDeadline := ProtocolRecordBoundary.deadline a.protocol
    (fun record member ↦ (ready record member).trans later)
    (before.ready.protocolClock.trans later) (prefix_completion i)
  have entry : ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i)
      (start i 0) 2871 a.memoryAfter a.protocolAfter := by
    simpa only [start, Nat.zero_mul, Nat.add_zero, Nat.add_comm 9820440] using aReady
  obtain ⟨b, bReady, extension, bCount, bBound, bDeadline⟩ :=
    CallerMaintenanceExecution.from_caller i legal entry aOld aDeadline.1
  obtain ⟨closed, bRecords, closedRecords⟩ := extension
  refine ⟨ExecutionComposition.sequential a b, bReady, ?_, bBound, bDeadline,
    pending, closed, ?_, aKeys, closedRecords⟩
  · change b.protocolAfter.records.length = _
    omega
  · change b.protocolAfter.records = _
    rw [bRecords, aRecords]

/-- A concrete entry witness for each frame, rather than an assumed successful execution. -/
theorem inhabited (i : Nat) (legal : i < 3) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env (operations i)
        (initial CallerPrefixInstances.resident) (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary (CallerPrefixInstances.outputs i) (finish i) 2871
        result.memoryAfter result.protocolAfter ∧ result.protocolAfter.records.length = 59022 := by
  have room : CallerPrefixInstances.resident.length ≤ 2871 := by
    simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs]
  have initialReady := ReadyPortExecution.Boundary.of_ready
    (ClosedExecutionEpoch.initial_boundary CallerPrefixInstances.resident 2871 room).readyOnly
  have entry := initialReady.later (Nat.zero_le (ReadoutServices.epoch i))
  obtain ⟨result, ready, count, _⟩ := from_caller i legal entry
    (by intro record member; simp [Protocol.initial] at member)
    (by intro record member; simp [Protocol.initial] at member)
    (by intro record member; simp [Protocol.initial] at member)
  exact ⟨result, ready, count⟩

#verify_clean prefix_completion
#verify_clean keys_below
#verify_clean from_caller
#verify_clean inhabited
end FormalRV.Examples.GE2021Readout.CallerMaintenanceChain
