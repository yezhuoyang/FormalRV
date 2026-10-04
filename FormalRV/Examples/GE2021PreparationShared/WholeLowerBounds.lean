import FormalRV.Examples.GE2021PreparationShared.WholeWitness
import FormalRV.QParamSpecSys.LowerBounds.ReleaseQubitFloor

/-! The printed lower bounds hold for every independently admitted reordering and
retiming of the complete preparation, not only for the compiler's concrete schedule. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeLowerBounds
open FormalRV.System.SysProg QParamSpecSys EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem released_width : (Lifetimes.releasedKeys env FinalRelease.op).length = 729 := by decide +kernel

theorem qubits {environment : String → Nat} {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {width : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing environment supply factories width program)
    (same : ProgramResourceBounds.SameInstructions WholeSource.operations candidate.ops) :
    729 ≤ candidate.ledger.peak := by
  have bound := ReleaseQubitFloor.every_schedule_floor candidate same FinalRelease.op
    (List.mem_append_right _ (List.mem_singleton_self _))
  have width : (Lifetimes.releasedKeys environment FinalRelease.op).length = 729 := released_width
  rw [width] at bound
  exact bound

theorem routing_work : ProgramResourceBounds.work Input.timing Input.program.env [] .routing
    WholeSource.operations = 116922000 :=
  (ServiceWorkTransport.image
    (ClosedOperationEnvironment.images env Input.program.env WholeSource.operations WholeWitness.closed)
    .routing).trans WholeSource.routing_work

theorem lower (supply : MachineContract.Supply) (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions WholeSource.operations candidate)
    (admitted : MachineContract.check Input.timing Input.program.env supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    116922000 ≤ MachineContract.capacity supply .routing *
      TextResourceAudit.completionNs Input.timing Input.program.env candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same admitted .routing
  rw [routing_work] at bound
  exact bound

theorem both {width : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing Input.program.env Input.supply [] width program)
    (same : ProgramResourceBounds.SameInstructions WholeSource.operations candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
    9743500 ≤ TextResourceAudit.completionNs Input.timing Input.program.env candidate.ops := by
  have bound := lower Input.supply candidate.ops candidate.ledger.peak same candidate.capacity
  change 116922000 ≤ 12 * _ at bound
  exact ⟨qubits candidate same, by omega⟩

#verify_clean released_width
#verify_clean qubits
#verify_clean routing_work
#verify_clean lower
#verify_clean both
end FormalRV.Examples.GE2021PreparationShared.WholeLowerBounds
