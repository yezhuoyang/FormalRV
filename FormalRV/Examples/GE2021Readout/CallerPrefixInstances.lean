import FormalRV.Examples.GE2021Readout.CallerPrefixExecution
import FormalRV.Examples.GE2021Readout.ReadoutServices

/-! Apply the same prefix execution theorem at every actual root caller position. Resident
qubits and retained record histories are inputs, not independently reset between calls. -/
namespace FormalRV.Examples.GE2021Readout.CallerPrefixInstances
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource Lifetimes
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

def values (i : Nat) := envOf (ReadoutServices.locals i ++ Input.program.witness)
def left (i : Nat) := 729*i
def right (i : Nat) := 1458-left i
def foreign (i : Nat) := ResidentMaintenance.beforeData (left i) ++
  ResidentMaintenance.afterData (left i) (right i)
def resident := VerifiedResources.dataInputs 2187
def ancillas (i : Nat) := ((List.range 55).map (fun j ↦ (Reg.anc, j))).map
  (CallerPrefixExecution.mapping (values i)).qubit
def outputs (i : Nat) := resident ++ ancillas i

theorem coordinates (i : Nat) (legal : i < 3) :
    CallerSurgery.data (values i) = left i ∧
      CallerPreparation.ancilla (values i) = 78679*i ∧
      CallerSurgery.record (values i) = 54*i ∧
      ActiveExtractionSource.syndrome (values i) = 59130+19656*i := by
  interval_cases i <;> decide +kernel

theorem total (i : Nat) (legal : i < 3) : left i+729+right i = 2187 := by
  dsimp [left, right]
  omega

theorem count (i : Nat) (legal : i < 3) : (foreign i).length = 1458 := by
  simp only [foreign, ResidentMaintenance.beforeData, ResidentMaintenance.afterData,
    List.length_append, List.length_map, List.length_range]
  have size := total i legal
  omega

theorem local_inputs (i : Nat) (legal : i < 3) :
    CallerPrefixExecution.inputs (values i) = MaintenanceIterations.inputs (left i) := by
  simp only [CallerPrefixExecution.inputs, ResidentSurgery.inputs, VerifiedResources.dataInputs,
    List.map_map, Function.comp_def, CallerPrefixExecution.mapping, RegisterOffset.frameRenaming,
    IdentityTransport.Renaming.ofIndices, CallerPrefixNormalization.quantum, LeafTemplate.qDelta,
    MaintenanceIterations.inputs, (coordinates i legal).1]

theorem input_order (i : Nat) (legal : i < 3) :
    resident.Perm (foreign i ++ CallerPrefixExecution.inputs (values i)) := by
  rw [local_inputs i legal]
  have split : resident = ResidentMaintenance.beforeData (left i) ++
      MaintenanceIterations.inputs (left i) ++
        ResidentMaintenance.afterData (left i) (right i) := by
    unfold resident
    rw [← total i legal]
    simp only [VerifiedResources.dataInputs, ResidentMaintenance.beforeData,
      ResidentMaintenance.afterData, MaintenanceIterations.inputs, List.range_add,
      List.map_append, List.map_map, Function.comp_def]
    simp only [Nat.add_comm]
  rw [split]
  simpa only [foreign, List.append_assoc] using
    (List.perm_append_comm (l₁ := MaintenanceIterations.inputs (left i))
      (l₂ := ResidentMaintenance.afterData (left i) (right i))).append_left
        (ResidentMaintenance.beforeData (left i))

theorem output_order (i : Nat) (legal : i < 3) :
    (foreign i ++ CallerPrefixExecution.outputs (values i)).Perm (outputs i) := by
  simpa only [CallerPrefixExecution.outputs, CallerPrefixExecution.inputs,
    ResidentSurgery.outputs, List.map_append, List.append_assoc, outputs, ancillas] using
    (input_order i legal).symm.append_right (ancillas i)

theorem outside (i : Nat) (legal : i < 3) : ∀ key ∈ foreign i, key.1 = .data ∧
    (key.2 < CallerSurgery.data (values i) ∨ CallerSurgery.data (values i)+729 ≤ key.2) := by
  rw [(coordinates i legal).1]
  intro key member
  rcases List.mem_append.mp member with before | after
  · obtain ⟨j, bound, rfl⟩ := List.mem_map.mp before
    exact ⟨rfl, Or.inl (List.mem_range.mp bound)⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp after
    exact ⟨rfl, Or.inr (Nat.le_add_right _ _)⟩

/-- Each real prefix reuses one proved implementation. The previous caller state is retained. -/
theorem from_caller (i : Nat) (legal : i < 3) {memory : Ledger} {history : Protocol.State}
    (before : ReadyPortExecution.Boundary resident (ReadoutServices.epoch i) 2871 memory history)
    (fresh : CallerPrefixExecution.Fresh (values i) history) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
          (ReadoutServices.epoch i)) memory history 2871,
      ReadyPortExecution.Boundary (outputs i) (9820440+ReadoutServices.epoch i) 2871
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = history.records.length+19710 ∧
      ∃ newRecords, result.protocolAfter.records = history.records ++ newRecords ∧
        (newRecords.map Protocol.Record.key).Perm
          (PrefixRecordInterface.keys.map
            (CallerPrefixExecution.mapping (values i)).classical) := by
  have sized : (foreign i).length+1413 = 2871 := by rw [count i legal]
  have boundary : ReadyPortExecution.Boundary
      (foreign i ++ CallerPrefixExecution.inputs (values i)) (ReadoutServices.epoch i)
      ((foreign i).length+1413) memory history := by
    rw [sized]
    exact before.reorder (input_order i legal)
  have called := CallerPrefixExecution.enter Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) (foreign i) (ReadoutLower.root_iteration_scope i)
    (outside i legal) boundary fresh
  rw [sized] at called
  obtain ⟨result, ready, records, ports⟩ := called
  exact ⟨result, ready.reorder (output_order i legal), records, ports⟩

theorem inhabited (i : Nat) (legal : i < 3) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env
        (CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
          (ReadoutServices.epoch i)) (initial resident) (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary (outputs i) (9820440+ReadoutServices.epoch i) 2871
        result.memoryAfter result.protocolAfter ∧ result.protocolAfter.records.length = 19710 := by
  have before : ReadyPortExecution.Boundary resident (ReadoutServices.epoch i) 2871
      (initial resident) (Protocol.initial []) := by
    apply ReadyPortExecution.Boundary.of_ready
    refine ⟨?_, ?_, Nat.zero_le _, ?_, ?_, Nat.zero_le _⟩
    · simp [initial, List.map_map, Function.comp_def]
    · intro lease member
      obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
      exact Nat.zero_le _
    · exact Nat.le_refl _
    · simp [initial, resident, VerifiedResources.dataInputs]
  obtain ⟨result, ready, records, _⟩ := from_caller i legal before (by
    intro record member
    simp [Protocol.initial] at member)
  exact ⟨result, ready, records⟩

#verify_clean coordinates
#verify_clean total
#verify_clean count
#verify_clean local_inputs
#verify_clean input_order
#verify_clean output_order
#verify_clean outside
#verify_clean from_caller
#verify_clean inhabited
end FormalRV.Examples.GE2021Readout.CallerPrefixInstances
