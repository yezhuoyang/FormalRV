import FormalRV.Examples.GE2021Readout.ResidentMaintenance
import FormalRV.Examples.GE2021Readout.MaintenanceServices
import FormalRV.Examples.GE2021Readout.MaintenanceLower
import FormalRV.QParamSpecSys.LowerBounds.OperationListFold

/-! Connect the preparation/surgery/active prefix to both other-patch maintenance calls.
These are exact compiled source components in the saved zero syndrome frame. The theorem
does not yet reconstruct the enclosing readout witness or execute its final decode/release.
No extraction body or loop is unfolded in this composition proof. -/
namespace FormalRV.Examples.GE2021Readout.ActiveMaintenanceChain
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource MachineContract
open ActivePrefixHistory (Below)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option Elab.async false

def bindings (patch : Nat) : Bindings :=
  [("rv_pabase",0), ("i",0), ("dataBlocks",3), ("rv_maint_patch",patch),
    ("rv_synbase",0), ("bits",1), ("gSep",1), ("pieceLen",1)]
def callOps (patch offset : Nat) := MaintenanceExpansion.operations (bindings patch) [] offset
def operations := (ActivePrefixCertificate.operations ++ callOps 1 0) ++ callOps 2 9660600
def ports := ResidentSurgery.outputs 2160

theorem supplied (patch : Nat) :
    ParameterScope.Supplies MaintenanceExpansion.scope ([] ++ bindings patch) := by
  intro name member
  have choices : "rv_pabase" = name ∨ "i" = name ∨ "dataBlocks" = name ∨
      "rv_maint_patch" = name ∨ "rv_synbase" = name ∨ "bits" = name ∨
      "gSep" = name ∨ "pieceLen" = name := by
    simpa [MaintenanceExpansion.scope, ParameterScope.names, bound] using member
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [bindings, bound]

theorem source (patch offset : Nat) : Expands Input.program.gadgets (bindings patch) [] []
    offset MaintenanceSource.loop (callOps patch offset) :=
  MaintenanceExpansion.source _ _ _ _ (by rfl) (supplied patch)

theorem normalized (patch offset : Nat) :
    NormalizedExecution.operations program.env (callOps patch offset) =
      MaintenanceIterations.operations 9 (patch*729) (patch*19656+19711)
        (patch*19656+137970) (offset+9820440) := by
  have saved := MaintenanceNormalization.normalized (bindings patch) [] offset (supplied patch)
  have data : MaintenanceNormalization.data (envOf ([] ++ bindings patch)) = patch*729 := by
    simp [MaintenanceNormalization.data, bindings, envOf]
  have ancilla : MaintenanceNormalization.ancilla (envOf ([] ++ bindings patch)) =
      patch*19656+19711 := by
    simp [MaintenanceNormalization.ancilla, bindings, envOf]
  have syndrome : MaintenanceNormalization.syndrome (envOf ([] ++ bindings patch)) =
      patch*19656+137970 := by
    simp [MaintenanceNormalization.syndrome, MaintenanceSource.readoutCount, bindings, envOf]
    omega
  simpa only [callOps, data, ancilla, syndrome] using saved

/-- The output of each proof is the actual input of the next; the 19,710 pending caller
records are retained across both closed maintenance calls. All 2,187 data qubits stay live. -/
theorem execution :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env operations
        (Lifetimes.initial (ResidentSurgery.inputs 2160)) (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary ports 29141640 2871
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = 59022 ∧
      (∀ record ∈ result.protocolAfter.records, Below 196938 record.key) := by
  obtain ⟨_, first, ready, recordCount, _, _⟩ := ActivePrefixCertificate.certified 1458
    Input.supply (by decide +kernel) (by intro axis; cases axis <;> decide +kernel)
  have older : ∀ record ∈ first.protocolAfter.records, Below 157626 record.key := by
    intro record member
    rcases ActivePrefixHistory.records first record member with other | lower
    · exact Or.inl other
    · exact Or.inr (by omega)
  obtain ⟨second, returned, count, bounds, _, _⟩ := ResidentMaintenance.enter
    9 729 729 39367 157626 9820440 (by decide) (by decide)
    first.memoryAfter first.protocolAfter ready older
  let sourceSecond := NormalizedExecution.of_equal (normalized 1 0) second
  have sourceReturned : ReadyPortExecution.Boundary ports 19481040 2871
      sourceSecond.memoryAfter sourceSecond.protocolAfter := by
    rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
    exact returned
  obtain ⟨combined, beforeThird, combinedRecords⟩ :=
    ReadyPortExecution.sequential first sourceSecond sourceReturned
  have middleCount : combined.protocolAfter.records.length = 39366 := by
    rw [combinedRecords, NormalizedExecution.protocol_after, count, recordCount]
  have middleBounds : ∀ record ∈ combined.protocolAfter.records, Below 177282 record.key := by
    rw [combinedRecords, NormalizedExecution.protocol_after]
    exact bounds
  obtain ⟨third, finalReady, finalCount, finalBounds, _, _⟩ := ResidentMaintenance.enter
    9 1458 0 59023 177282 19481040 (by decide) (by decide)
    combined.memoryAfter combined.protocolAfter beforeThird middleBounds
  let sourceThird := NormalizedExecution.of_equal (normalized 2 9660600) third
  have sourceFinal : ReadyPortExecution.Boundary ports 29141640 2871
      sourceThird.memoryAfter sourceThird.protocolAfter := by
    rw [NormalizedExecution.memory_after, NormalizedExecution.protocol_after]
    exact finalReady
  obtain ⟨result, final, records⟩ :=
    ReadyPortExecution.sequential combined sourceThird sourceFinal
  refine ⟨result, final, ?_, ?_⟩
  · rw [records, NormalizedExecution.protocol_after, finalCount, middleCount]
  · rw [records, NormalizedExecution.protocol_after]
    exact finalBounds

theorem completion : TextResourceAudit.completionNs Input.timing program.env operations ≤
    29141640 := by
  have first := ActivePrefixCertificate.completion
  have second := MaintenanceTiming.source (bindings 1) [] 0 (supplied 1)
  have third := MaintenanceTiming.source (bindings 2) [] 9660600 (supplied 2)
  rw [operations, OperationListFold.completion_append, OperationListFold.completion_append]
  exact max_le (max_le (first.trans (by decide)) (second.trans (by decide))) third

theorem routing_work : ProgramResourceBounds.work Input.timing program.env [] .routing
    operations = 342144000 := by
  rw [operations, ServiceWorkTransport.append, ServiceWorkTransport.append,
    ActivePrefixCertificate.routing_work]
  have second : ProgramResourceBounds.work Input.timing program.env [] .routing
      (callOps 1 0) = 113724000 :=
    MaintenanceLower.source_work (bindings 1) [] 0 (supplied 1)
  have third : ProgramResourceBounds.work Input.timing program.env [] .routing
      (callOps 2 9660600) = 113724000 :=
    MaintenanceLower.source_work (bindings 2) [] 9660600 (supplied 2)
  rw [second, third]

theorem lower_every_machine (machine : Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions operations candidate)
    (accepted : MachineContract.check Input.timing program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    342144000 ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing program.env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rwa [routing_work] at bound

#verify_clean supplied
#verify_clean source
#verify_clean normalized
#verify_clean execution
#verify_clean completion
#verify_clean routing_work
#verify_clean lower_every_machine
end FormalRV.Examples.GE2021Readout.ActiveMaintenanceChain
