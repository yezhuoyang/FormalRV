import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! A hand-calculated mixed call/decoder loop. Its independent whole-source certificate
checks the opaque reservations as well as the 12 physical operations. The decoder service
work supplies a lower bound over independently admitted alternative instruction schedules. -/
namespace FormalRV.Examples.ScalableResourceBounds.MixedCallDecoder
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/mixed_call_decoder.sysprog"

theorem exact_resources : TextResourceAudit.ScheduledMatches certificate 2 7800 ∧
    source_services.memory.final.peak = 2 ∧ raw.length = 12 := by decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak ∧ 3300 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem all_reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

theorem full_call_returns {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0
      program.body finish) : finish ≤ 7800 := vm_certificate.source.call_returns event

theorem decoder_work : ProgramResourceBounds.work timing program.env factories .decoders raw = 3300 := by
  decide +kernel

#verify_clean exact_resources
#verify_clean every_schedule
#verify_clean all_reserved_services
#verify_clean full_call_returns
#verify_clean decoder_work
end FormalRV.Examples.ScalableResourceBounds.MixedCallDecoder
