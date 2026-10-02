import FormalRV.Examples.GE2021Readout.MaintenanceExecution
import FormalRV.Examples.GE2021Readout.MaintenanceControl

/-! Inhabit the source-linked maintenance theorem with an actual caller frame. As with the
earlier entry control, this does not certify the surgery prefix that creates the entry state. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceExecutionControl
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
open ClosedExecutionEpoch MaintenanceNormalization
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option Elab.async false

def values (name : String) : Nat :=
  if name == "dataBlocks" then 2 else
    if name == "rv_maint_patch" || name == "bits" || name == "gSep" then 1 else 0
def globals : Bindings := MaintenanceExpansion.scope.map (fun name ↦ (name, values name))

theorem supplied : ParameterScope.Supplies MaintenanceExpansion.scope ([] ++ globals) := by
  intro name known
  simpa [globals, ParameterScope.names, bound, List.find?_map, Function.comp_def] using known

theorem coordinates : data (envOf globals) = 729 ∧ ancilla (envOf globals) = 39367 ∧
    syndrome (envOf globals) = 78786 := by decide +kernel

theorem inhabited_entry :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (MaintenanceExpansion.operations globals [] 0) MaintenanceControl.beforeMemory
        MaintenanceControl.history 2142,
      ReadyBoundary (MaintenanceControl.foreign.map Lifetimes.Lease.key ++
        MaintenanceIterations.inputs 729) 19481040 2142 result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 39366 ∧
      Protocol.complete result.protocolAfter = false := by
  have before : ReadyBoundary (MaintenanceIterations.inputs (data (envOf ([] ++ globals))))
      (0 + 9820440) 1358 MaintenanceControl.memory MaintenanceControl.history := by
    simpa only [List.nil_append, coordinates.1, Nat.zero_add] using MaintenanceControl.before_ready
  have older : ∀ record ∈ MaintenanceControl.history.records,
      record.key.1 ≠ .syndrome ∨ record.key.2 < syndrome (envOf ([] ++ globals)) := by
    intro record present
    rcases MaintenanceControl.history_older record present with other | smaller
    · exact Or.inl other
    · rw [List.nil_append, coordinates.2.2]
      exact Or.inr (by omega)
  have away : ∀ lease ∈ MaintenanceControl.foreign,
      ExtractionFrame.outside (data (envOf ([] ++ globals)))
        (ancilla (envOf ([] ++ globals))) lease := by
    intro lease present
    have disjoint := ExtractionFrame.caller_separate 729 0 0 9820440 lease present
    rw [List.nil_append, coordinates.1, coordinates.2.1]
    refine ⟨disjoint.1, ?_⟩
    intro kind
    have lower := disjoint.2 kind
    omega
  have bound : max 2142 (MaintenanceControl.foreign.length + 1358) = 2142 := by
    simp [MaintenanceControl.foreign, ExtractionFrame.otherData, ExtractionFrame.surgery]
  have execution := MaintenanceExecution.framed globals [] 0 []
    supplied rfl MaintenanceControl.memory MaintenanceControl.history before older
    MaintenanceControl.foreign 2142 away MaintenanceControl.foreign_ready
  rw [bound] at execution
  obtain ⟨_, result, ready, records, complete⟩ := execution
  refine ⟨result, ?_, ?_, ?_⟩
  · simpa only [List.nil_append, coordinates.1, Nat.zero_add] using ready
  · rw [records, List.length_append, MaintenanceIterations.count]
    simp [MaintenanceControl.history]
  · rw [complete]
    have pending : (⟨(.syndrome, 0), 9820440, none⟩ : Protocol.Record) ∈
        MaintenanceControl.history.records := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
    cases status : Protocol.complete MaintenanceControl.history with
    | false => rfl
    | true =>
      have bad := List.all_eq_true.mp status _ pending
      change false = true at bad
      cases bad

#verify_clean supplied
#verify_clean coordinates
#verify_clean inhabited_entry
end FormalRV.Examples.GE2021Readout.MaintenanceExecutionControl
