import FormalRV.Examples.GE2021Readout.ActiveExtractionResources
import FormalRV.QParamSpecSys.SourceAssembly.MaterializeScopeExtension
import FormalRV.QParamSpecSys.Normalization.NormalizedExecutionComposition

/-! One source-linked resource theorem for the actual prefix through active extraction.
This is an open gadget fragment: its pending records and live surgery ancillas are explicit
outputs, not silently discarded. All supply capacities are inputs to the theorem. -/
namespace FormalRV.Examples.GE2021Readout.ActivePrefixCertificate
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract GadgetServices GE2021Round
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def globals := SurgerySource.bindings 0 ++ [("rv_synbase", 0)]
def fragment : SysProg := .seq (.seq PreparationSource.preparation SurgerySource.loop)
  ActiveExtractionSource.loop
def operations := PreparationSurgeryResources.sourceOps 0 ++
  ActiveExtractionSource.operations globals [] 0

theorem supplied : ParameterScope.Supplies ActiveExtractionSource.scope ([] ++ globals) := by
  intro name known
  have choices : "rv_database" = name ∨ "pBase" = name ∨ "numMults" = name ∨
      "wBase" = name ∨ "i" = name ∨ "rv_pabase" = name ∨ "dataBlocks" = name ∨
      "rv_synbase" = name := by
    simpa [ActiveExtractionSource.scope, ParameterScope.names, bound] using known
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem actual_prefix : ∃ rest, PreparationSource.iteration =
    .seq PreparationSource.allocation (.seq PreparationSource.plus
      (.seq PreparationSource.batches (.seq SurgerySource.loop
        (.seq ActiveExtractionSource.loop rest)))) := ⟨_, rfl⟩

theorem source : Expands Input.program.gadgets globals [] [] 0 fragment operations := by
  apply Expands.seq
  · apply MaterializeScopeExtension.expands (targetLocals := [])
      (global := BindingExtension.append (SurgerySource.bindings 0) [("rv_synbase", 0)])
    · apply Expands.seq
      · exact PreparationSource.source _ [] 0 [] PreparationExecution.supplied
      · exact SurgeryExpansion.source _ [] 0 [] SurgeryExecution.supplied
    · exact BindingExtension.append (SurgerySource.bindings 0) [("rv_synbase", 0)]
  · exact ActiveExtractionSource.source globals [] 0 [] (by rfl) supplied

theorem active_coordinates : NormalizedExecution.operations Resource.program.env
    (ActiveExtractionSource.operations globals [] 0) =
    ExtractionFrame.operations 27 0 55 0 267840 := by
  exact ActiveExtractionSource.normalized globals [] 0

theorem normalized : NormalizedExecution.operations Resource.program.env operations =
    ActiveExtractionResources.operations 27 0 55 0 0 := by
  have prepared : NormalizedExecution.operations Resource.program.env
      (PreparationSurgeryResources.sourceOps 0) = PreparationSurgeryResources.physical 0 :=
    PreparationSurgeryResources.normalized 0
  have active := active_coordinates
  change NormalizedExecution.operations Resource.program.env (_ ++ _) = _
  simp only [NormalizedExecution.operations, List.map_append] at prepared active ⊢
  rw [prepared, active]
  rfl

theorem admitted (extra : Nat) (machine : Supply) (room : extra+1413 ≤ machine.qubits)
    (capacities : ∀ axis,
      ActiveExtractionResources.profile.capacity axis ≤ capacity machine axis) :
    MachineContract.check Input.timing Resource.program.env machine (extra+1413) operations
      (VerifiedResources.factoryDemand []) = true := by
  rw [OperandNormalizationAdmission.capacity, ← PayloadNormalization.capacity]
  change MachineContract.check Input.timing Resource.program.env machine (extra+1413)
    (NormalizedExecution.operations Resource.program.env operations)
      (VerifiedResources.factoryDemand []) = true
  rw [normalized]
  exact ActiveExtractionResources.admitted 27 0 55 0 0 (extra+1413) machine room capacities

theorem completion : TextResourceAudit.completionNs Input.timing Resource.program.env
    operations ≤ 9820440 := by
  rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion]
  change TextResourceAudit.completionNs Input.timing Resource.program.env
    (NormalizedExecution.operations Resource.program.env operations) ≤ 9820440
  rw [normalized]
  exact ActiveExtractionResources.completion 27 0 55 0 0

/-- Inhabited execution and admission share the same exact source operations and machine.
The only machine premises are explicit capacity inequalities, not an assumed successful run. -/
theorem certified (extra : Nat) (machine : Supply) (room : extra+1413 ≤ machine.qubits)
    (capacities : ∀ axis,
      ActiveExtractionResources.profile.capacity axis ≤ capacity machine axis) :
    Expands Input.program.gadgets globals [] [] 0 fragment operations ∧
    ∃ result : ExecutionComposition.Certificate Input.timing Resource.program.env operations
        (Lifetimes.initial (ResidentSurgery.inputs (702+extra))) (Protocol.initial [])
        (extra+1413),
      ReadyPortExecution.Boundary (ResidentSurgery.outputs (702+extra)) 9820440 (extra+1413)
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 19710 ∧
      MachineContract.check Input.timing Resource.program.env machine (extra+1413) operations
        (VerifiedResources.factoryDemand []) = true ∧
      TextResourceAudit.completionNs Input.timing Resource.program.env operations ≤ 9820440 := by
  obtain ⟨saved, ready, records⟩ := ActiveExtractionExecution.after_surgery 27 extra (by decide)
  let result := NormalizedExecution.of_suffix_equal active_coordinates saved
  exact ⟨source, result, ready, records, admitted extra machine room capacities, completion⟩

theorem routing_work : ProgramResourceBounds.work Input.timing Resource.program.env [] .routing
    operations = 114696000 := by
  rw [OperandNormalization.work, ← PayloadNormalization.work]
  change ProgramResourceBounds.work Input.timing Resource.program.env [] .routing
    (NormalizedExecution.operations Resource.program.env operations) = 114696000
  rw [normalized]
  exact ActiveExtractionResources.routing_work 27 0 55 0 0

theorem lower_every_machine (machine : Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions operations candidate)
    (accepted : MachineContract.check Input.timing Resource.program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    114696000 ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing Resource.program.env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rwa [routing_work] at bound

#verify_clean actual_prefix
#verify_clean supplied
#verify_clean source
#verify_clean active_coordinates
#verify_clean normalized
#verify_clean admitted
#verify_clean completion
#verify_clean certified
#verify_clean routing_work
#verify_clean lower_every_machine
end FormalRV.Examples.GE2021Readout.ActivePrefixCertificate
