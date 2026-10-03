import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25ServiceBounds
import FormalRV.QParamSpecSys.ServiceWorkReuse
import FormalRV.QParamSpecSys.DeclaredLowerBounds

/-! The printed 189000 ns lower bound follows from routing work, independently of instruction
start times and order. The current trace witnesses primitive machine admission. Physical
protocol/SSA admission remains a separate obligation for the complete resource certificate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25LowerBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem routing_work : ProgramResourceBounds.work timing program.env factories .routing
    Surface25Trace.ops = 3024000 := by
  calc
    _ = ServiceWorkReuse.area (claimData .routing) :=
      (ServiceWorkReuse.windows_area timing program.env factories .routing Surface25Trace.ops).symm
    _ = ServiceWorkReuse.area routingClaims := congrArg ServiceWorkReuse.area routing_exact.symm
    _ = 3024000 := by decide +kernel

def lower : AuthoredResourceSpec.Budget := ⟨625, 189000⟩

theorem declared : DeclaredLowerBounds.readLower fields = some lower := by rfl

def certificate : DeclaredLowerBounds.ServiceCertificate fields timing program.env supply
    factories Surface25Trace.ops 625 where
  lower := lower
  declared := declared
  initialQubits := Nat.le_refl _
  axis := .routing
  work := by rw [routing_work]; decide +kernel

theorem any_supply {alternative : MachineContract.Supply} {peak : Nat} {candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions Surface25Trace.ops candidate)
    (accepted : MachineContract.check timing program.env alternative peak candidate
      (VerifiedResources.factoryDemand factories) = true) :
    3024000 ≤ MachineContract.capacity alternative .routing *
      TextResourceAudit.completionNs timing program.env candidate := by
  rw [← routing_work]
  exact ServiceWorkReuse.every_machine_schedule same accepted .routing

theorem every_machine_schedule {peak : Nat} {candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions Surface25Trace.ops candidate)
    (accepted : MachineContract.check timing program.env supply peak candidate
      (VerifiedResources.factoryDemand factories) = true) :
    189000 ≤ TextResourceAudit.completionNs timing program.env candidate := by
  have area := any_supply same accepted
  change 3024000 ≤ 16 * _ at area
  omega

theorem every_full_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions Surface25Trace.ops candidate.ops) :
    625 ≤ candidate.ledger.peak ∧
      189000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  certificate.every_schedule candidate same

theorem primitive_machine_witness : ∃ peak, MachineContract.check timing program.env supply
    peak Surface25Trace.ops (VerifiedResources.factoryDemand factories) = true :=
  ⟨_, Surface25ServiceBounds.canonical⟩

#verify_clean routing_work
#verify_clean declared
#verify_clean certificate
#verify_clean any_supply
#verify_clean every_machine_schedule
#verify_clean every_full_schedule
#verify_clean primitive_machine_witness
end FormalRV.Audit.SystemPaperInputs.Surface25LowerBounds
