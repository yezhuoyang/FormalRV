import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedProtocol
import FormalRV.QParamSpecSys.ServiceWorkTransport

/-! Schedule-independent service-work floors for arbitrary repetition counts. All instruction
multiplicities and identities are preserved; candidate order and start times are unrestricted.
Machine capacities remain explicit, and these lower bounds do not assume the VM's chosen timing. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedLowerBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds Surface25RepeatedProtocol
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem body_work (i : Nat) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env factories axis (body i) =
      ProgramResourceBounds.work timing program.env factories axis Surface25Trace.ops := by
  unfold body Surface25ProtocolHistory.scheduledOps Surface25RegisterFamily.relocated
  rw [ServiceWorkTransport.shift]
  exact ServiceWorkTransport.image
    (RegisterOffset.images program.env (quantum i) (classical i) Surface25Trace.ops) axis

theorem all_work (n : Nat) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env factories axis (operations n) =
      ProgramResourceBounds.work timing program.env factories axis Surface25Trace.ops * n :=
  ServiceWorkTransport.iterations body _ n (fun i _ ↦ body_work i axis)

theorem routing_work (n : Nat) :
    ProgramResourceBounds.work timing program.env factories .routing (operations n) =
      3024000 * n := by rw [all_work, Surface25LowerBounds.routing_work]

theorem any_supply (n : Nat) {alternative : MachineContract.Supply} {peak : Nat}
    {candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions (operations n) candidate)
    (accepted : MachineContract.check timing program.env alternative peak candidate
      (VerifiedResources.factoryDemand factories) = true) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env factories axis Surface25Trace.ops * n ≤
      MachineContract.capacity alternative axis *
        TextResourceAudit.completionNs timing program.env candidate := by
  rw [← all_work]
  exact ServiceWorkReuse.every_machine_schedule same accepted axis

theorem every_machine_schedule (n : Nat) {peak : Nat} {candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions (operations n) candidate)
    (accepted : MachineContract.check timing program.env supply peak candidate
      (VerifiedResources.factoryDemand factories) = true) :
    189000 * n ≤ TextResourceAudit.completionNs timing program.env candidate := by
  have area := any_supply n same accepted .routing
  rw [Surface25LowerBounds.routing_work] at area
  change 3024000 * n ≤ 16 * _ at area
  omega

theorem every_full_schedule (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions (operations n) candidate.ops) :
    625 ≤ candidate.ledger.peak ∧
      189000 * n ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  ⟨ProgramResourceBounds.data_qubit_floor candidate,
    every_machine_schedule n same candidate.capacity⟩

#verify_clean body_work
#verify_clean all_work
#verify_clean routing_work
#verify_clean any_supply
#verify_clean every_machine_schedule
#verify_clean every_full_schedule
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedLowerBounds
