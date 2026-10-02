import FormalRV.Examples.GE2021Readout.MaintenanceNormalization
import FormalRV.Examples.GE2021Round.RepetitionResource

/-! A schedule-independent routing-capacity lower bound for the actual maintenance source.
Its machine timing is fixed; the routing supply remains a parameter. This is a work bound,
not a claim that the emitted schedule is optimal or a whole-readout causal lower bound. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceLower
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem batch_work : ProgramResourceBounds.work timing program.env [] .routing
    (MaintenanceBatch.operations 3) = 12636000 := by
  rw [MaintenanceBatch.operations, ServiceWorkTransport.append]
  have rounds : ProgramResourceBounds.work timing program.env [] .routing
      (Repetition.operations 3) = 4212000 * 3 := by
    apply ServiceWorkTransport.iterations
    intro i _
    rw [ServiceWorkTransport.shift]
    unfold Repetition.body
    rw [ServiceWorkTransport.image
      (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i)
        LeafInput.leafOps)]
    exact RepetitionResource.local_routing_work
  rw [rounds]
  rfl

theorem iterations_work (n data ancilla syndrome epoch : Nat) :
    ProgramResourceBounds.work timing program.env [] .routing
      (MaintenanceIterations.operations n data ancilla syndrome epoch) = 12636000 * n := by
  apply ServiceWorkTransport.iterations
  intro j _
  rw [ServiceWorkTransport.shift]
  unfold MaintenanceIterations.body
  rw [ServiceWorkTransport.image (RegisterOffset.images program.env
    (MaintenanceIterations.quantum data ancilla j) (MaintenanceIterations.classical syndrome j)
    (MaintenanceBatch.operations 3))]
  exact batch_work

theorem source_work (globals locals : Bindings) (offset : Nat)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) :
    ProgramResourceBounds.work timing program.env [] .routing
      (MaintenanceExpansion.operations globals locals offset) = 113724000 := by
  rw [OperandNormalization.work]
  rw [← PayloadNormalization.work]
  rw [MaintenanceNormalization.normalized globals locals offset supplied, iterations_work]

/-- Every admitted retiming/reordering of these source instructions must supply this work. -/
theorem every_machine (globals locals : Bindings) (offset : Nat)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals))
    {body : SysProg} {machine : MachineContract.Supply} {dataQubits : Nat}
    (candidate : VerifiedResources.Certificate timing program.env machine [] dataQubits body)
    (same : ProgramResourceBounds.SameInstructions
      (MaintenanceExpansion.operations globals locals offset) candidate.ops) :
    113724000 ≤ machine.routedQubitsPerUs *
      TextResourceAudit.completionNs timing program.env candidate.ops := by
  have bound := ServiceWorkReuse.every_machine_schedule same candidate.capacity .routing
  rw [source_work globals locals offset supplied] at bound
  exact bound

theorem fixed_machine (globals locals : Bindings) (offset : Nat)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals))
    {body : SysProg} {dataQubits : Nat}
    (candidate : VerifiedResources.Certificate timing program.env supply [] dataQubits body)
    (same : ProgramResourceBounds.SameInstructions
      (MaintenanceExpansion.operations globals locals offset) candidate.ops) :
    9477000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have bound := every_machine globals locals offset supplied candidate same
  change 113724000 ≤ 12 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

#verify_clean batch_work
#verify_clean iterations_work
#verify_clean source_work
#verify_clean every_machine
#verify_clean fixed_machine
end FormalRV.Examples.GE2021Readout.MaintenanceLower
