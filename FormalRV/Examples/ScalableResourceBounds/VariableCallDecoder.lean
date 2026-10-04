import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Zero-, one- and two-sample opaque calls interleave with variable-length decoder loops.
The concrete resource proof includes the empty call, retained caller data, private release,
fresh record identities, and both authored time bounds under the printed machine. -/
namespace FormalRV.Examples.ScalableResourceBounds.VariableCallDecoder
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/variable_call_decoder.sysprog"

theorem exact_resources : TextResourceAudit.ScheduledMatches certificate 2 9000 ∧
    source_services.memory.final.peak = 2 ∧ raw.length = 12 := by decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 1 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    1 ≤ candidate.ledger.peak ∧ 3600 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem classical_work : ProgramResourceBounds.work timing program.env factories .classical raw =
    7200 := by decide +kernel

theorem all_reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤ MachineContract.capacity supply axis :=
  vm_certificate.source.reserved_services axis time

theorem full_call_returns {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0 program.body finish) :
    finish ≤ 9000 := vm_certificate.source.call_returns event

#verify_clean exact_resources
#verify_clean every_schedule
#verify_clean classical_work
#verify_clean all_reserved_services
#verify_clean full_call_returns
end FormalRV.Examples.ScalableResourceBounds.VariableCallDecoder
