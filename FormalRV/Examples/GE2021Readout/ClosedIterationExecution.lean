import FormalRV.Examples.GE2021Readout.FinalizationLifetime
import FormalRV.Examples.GE2021Readout.FinalizationProtocol

/-! Close the connected first readout frame. This is still a component certificate in the
saved register frame, not a theorem about the enclosing caller or all readout iterations. -/
namespace FormalRV.Examples.GE2021Readout.ClosedIterationExecution
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
set_option Elab.async false

def operations := ActiveMaintenanceChain.operations ++ FinalizationSource.operations

theorem execution :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env operations
        (Lifetimes.initial (VerifiedResources.dataInputs 2187)) (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary (VerifiedResources.dataInputs 2187) 29268715 2871
        result.memoryAfter result.protocolAfter ∧
      VerifiedResources.closed result.memoryAfter = true ∧
      Protocol.complete result.protocolAfter = true := by
  obtain ⟨prior, boundary, _, _⟩ := ActiveMaintenanceChain.execution
  obtain ⟨memory, ran, ports, peak, closed, ready, clock⟩ :=
    FinalizationLifetime.enter 2187 2871 boundary
  let physical : ExecutionComposition.Certificate Input.timing program.env
      FinalizationSource.physical prior.memoryAfter prior.protocolAfter 2871 :=
    ⟨memory, FinalizationProtocol.final prior.protocolAfter, ran,
      FinalizationProtocol.run prior.protocol, peak⟩
  let source := NormalizedExecution.of_equal FinalizationSource.normalized physical
  let result := ExecutionComposition.sequential prior source
  have memoryAfter : result.memoryAfter = memory :=
    NormalizedExecution.memory_after FinalizationSource.normalized physical
  have protocolAfter : result.protocolAfter = FinalizationProtocol.final prior.protocolAfter :=
    NormalizedExecution.protocol_after FinalizationSource.normalized physical
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [memoryAfter, protocolAfter]
    refine ⟨⟨rfl, ready, clock, ?_, peak, ?_⟩, ports⟩
    · simpa only [List.length_map] using Lifetimes.run_live_le_peak
        (by simpa only [List.length_map] using boundary.ready.sane) ran
    · change 29268715 ≤ 29268715
      exact Nat.le_refl _
  · rw [memoryAfter]; exact closed
  · rw [protocolAfter]; exact FinalizationProtocol.complete prior.protocol

theorem completion : TextResourceAudit.completionNs Input.timing program.env operations ≤
    29268715 := by
  have tailBound : TextResourceAudit.completionNs Input.timing program.env
      FinalizationSource.operations ≤ 29268715 := by
    rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion]
    change TextResourceAudit.completionNs Input.timing program.env
      (NormalizedExecution.operations program.env FinalizationSource.operations) ≤ 29268715
    rw [FinalizationSource.normalized]
    exact FinalizationSource.completion
  rw [operations, OperationListFold.completion_append]
  exact max_le (ActiveMaintenanceChain.completion.trans (by decide)) tailBound

theorem routing_work : ProgramResourceBounds.work Input.timing program.env [] .routing
    operations = 342144000 := by
  rw [operations, ServiceWorkTransport.append, ActiveMaintenanceChain.routing_work]
  have tailWork : ProgramResourceBounds.work Input.timing program.env [] .routing
      FinalizationSource.operations = 0 := by
    rw [OperandNormalization.work, ← PayloadNormalization.work]
    change ProgramResourceBounds.work Input.timing program.env [] .routing
      (NormalizedExecution.operations program.env FinalizationSource.operations) = 0
    rw [FinalizationSource.normalized]
    decide +kernel
  rw [tailWork, Nat.add_zero]

theorem lower_every_machine (machine : MachineContract.Supply) (peak : Nat) (candidate : List SysOp)
    (same : ProgramResourceBounds.SameInstructions operations candidate)
    (accepted : MachineContract.check Input.timing program.env machine peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    342144000 ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs Input.timing program.env candidate := by
  have lower := ServiceWorkReuse.every_machine_schedule same accepted .routing
  rwa [routing_work] at lower

#verify_clean execution
#verify_clean completion
#verify_clean routing_work
#verify_clean lower_every_machine
end FormalRV.Examples.GE2021Readout.ClosedIterationExecution
