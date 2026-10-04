import FormalRV.QParamSpecSys.Guarded.GuardedCallClock
import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-! The shifted implementation preserves exact private return leases, not only their keys.
The existing private-execution law removes differences in borrowed readiness before entry.
Consequently its caller summary is precisely the canonical translated frame summary.
-/
namespace FormalRV.QParamSpecSys.GuardedClockReturns

open FormalRV.System.SysProg Lifetimes CallLifetimeContract GuardedCallInterface
open SystemInstrumentTrace
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {interface : Interface}
  {protocol : Protocol.State} {events : List Event}

theorem exact_outputs (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      interface protocol events) :
    (GuardedCallClock.implementation delta saved).summary.outputs =
      saved.summary.outputs.map (ClockTranslation.lease delta) := by
  have reference : Lifetimes.run timing env
      (saved.body.ops.map (ClockTranslation.operation env delta))
      (ClockTranslation.memory delta (initial interface.borrowed)) =
        some (ClockTranslation.memory delta saved.body.execution.memoryAfter) := by
    rw [ClockTranslation.memory_run, saved.body.execution.lifetime]
    rfl
  have initialEqual : retained interface.borrowed (initial interface.borrowed) =
      retained interface.borrowed (ClockTranslation.memory delta (initial interface.borrowed)) := by
    rw [CallEntryReadiness.initial_private_empty]
    symm
    apply LifetimeLeaseRefinement.initial_private_from_keys
    simpa only [ClockLifetimeContract.memory_keys, initial, List.map_map, Function.comp_def,
      List.map_id'] using List.Perm.refl interface.borrowed
  have exactPrivate := LifetimeLeaseRefinement.run_private_equal initialEqual
    (GuardedCallClock.body delta saved).execution.lifetime reference
  simpa only [retained, ClockTranslation.memory, List.filter_map, Function.comp_def,
    ClockTranslation.lease] using exactPrivate

theorem exact_summary (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      interface protocol events) :
    (GuardedCallClock.implementation delta saved).summary =
      ClockTranslation.frameSummary delta saved.summary := by
  have outputs := exact_outputs delta saved
  change (GuardedCallClock.interface delta interface).summary
    (retained interface.borrowed (GuardedCallClock.body delta saved).execution.memoryAfter) = _
  rw [show retained interface.borrowed
      (GuardedCallClock.body delta saved).execution.memoryAfter =
        saved.summary.outputs.map (ClockTranslation.lease delta) from outputs]
  rfl

#verify_clean exact_outputs
#verify_clean exact_summary

end FormalRV.QParamSpecSys.GuardedClockReturns
