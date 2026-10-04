import FormalRV.Examples.GadgetServices.CompositeCalls
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.CallMemory.ClockFrames

/-! Symbolic transport reuses the original nested execution and service proofs. A separately
admitted delayed text file checks that its actual operations are exactly the translated trace.
-/
namespace FormalRV.Examples.GadgetServices.ClockProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def original := ClockTranslation.ofVerified CompositeCalls.certificate.execution.region
def translated (delta : Nat) := ClockTranslation.execution delta original

theorem physical_peak (delta : Nat) : (translated delta).memoryAfter.peak ≤ 4 :=
  (translated delta).peakBound

theorem all_reserved_services (delta : Nat) (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load (CompositeCalls.caller.groups.map (ClockTranslation.group delta)) axis time ≤
      MachineContract.capacity CompositeCalls.supply axis :=
  ClockTranslation.reserved_all_times delta CompositeCalls.caller.groups
    (MachineContract.capacity CompositeCalls.supply) CompositeCalls.all_services axis time

theorem opaque_execution (delta : Nat) :
    CallMemory.run CompositeCalls.timing CompositeCalls.program.env
      ((CallMemory.events CompositeCalls.program.env CompositeCalls.caller.actions).map
        (ClockTranslation.frameEvent CompositeCalls.program.env delta))
      (ClockTranslation.frameState delta (CallMemory.initial (VerifiedResources.dataInputs 2))) =
      some (ClockTranslation.frameState delta CompositeCalls.admitted.memory.final) := by
  have executed : CallMemory.run CompositeCalls.timing CompositeCalls.program.env
      (CallMemory.events CompositeCalls.program.env CompositeCalls.caller.actions)
      (CallMemory.initial (VerifiedResources.dataInputs 2)) =
      some CompositeCalls.admitted.memory.final := CompositeCalls.admitted.memory.executed
  rw [ClockTranslation.frame_run, executed]
  rfl

theorem opaque_peak (delta : Nat) :
    (ClockTranslation.frameState delta CompositeCalls.admitted.memory.final).peak ≤ 4 :=
  CompositeCalls.admitted.memoryBudget

namespace Delayed
sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/composite_delayed.sysprog"

theorem actual_trace_is_translation : ops =
    CompositeCalls.ops.map (ClockTranslation.operation CompositeCalls.program.env 700) :=
  by decide +kernel

theorem actual_events_are_translation :
    CallMemory.events program.env source_services.block.actions =
      (CallMemory.events CompositeCalls.program.env CompositeCalls.caller.actions).map
        (ClockTranslation.frameEvent CompositeCalls.program.env 700) := by decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 4200 :=
  by decide +kernel

theorem outer_return_horizon :
    SourceCompletion.check timing program.gadgets program.witness specFields 8 [] [] 0
      program.body 4700 = true ∧
    SourceCompletion.check timing program.gadgets program.witness specFields 8 [] [] 0
      program.body 4699 = false := by decide +kernel

#verify_clean actual_trace_is_translation
#verify_clean actual_events_are_translation
#verify_clean vm_certificate
#verify_clean hand_observation
#verify_clean outer_return_horizon
end Delayed

#verify_clean translated
#verify_clean physical_peak
#verify_clean all_reserved_services
#verify_clean opaque_execution
#verify_clean opaque_peak
end FormalRV.Examples.GadgetServices.ClockProofs
