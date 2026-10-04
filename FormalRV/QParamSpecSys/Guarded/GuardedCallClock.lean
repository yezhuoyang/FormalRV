import FormalRV.QParamSpecSys.Instrument.SystemPathClock
import FormalRV.QParamSpecSys.Guarded.GuardedCallInterface
import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.CallMemory.ClockFrames

/-! Move an arbitrary guarded local implementation to a later epoch without rerunning it.
Canonical zero-ready borrowed inputs are retained through the existing readiness equivalence.
Actual private returns, protocol readiness, the fixed footprint, private space and every service
axis are preserved. Caller admission at the new epoch remains a separate obligation.
-/
namespace FormalRV.QParamSpecSys.GuardedCallClock

open FormalRV.System.SysProg Lifetimes SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface CallLifetimeContract
set_option autoImplicit false
set_option maxHeartbeats 1600000

def interface (delta : Nat) (original : Interface) : Interface where
  reservation := ClockTranslation.reservation delta original.reservation
  ordered := Nat.add_le_add_right original.ordered delta
  borrowed := original.borrowed
  privateKeys := original.privateKeys
  privateSlots := original.privateSlots

def cap (delta : Nat) (lease : Lease) : Lease :=
  {lease with busyUntil := max delta lease.busyUntil}

theorem retained_normalized (delta : Nat) (inputs : List Key) {actual reference : Ledger}
    (same : LifetimeReadiness.normalize delta actual =
      LifetimeReadiness.normalize delta (ClockTranslation.memory delta reference)) :
    (retained inputs actual).map (cap delta) =
      (retained inputs reference).map (ClockTranslation.lease delta) := by
  have outputs := congrArg (retained inputs) same
  simpa [retained, LifetimeReadiness.normalize, ClockTranslation.memory, cap,
    ClockTranslation.lease, List.filter_map, List.map_map, Function.comp_def,
    max_eq_right (Nat.le_add_left _ _)] using outputs

theorem valid_uncap (delta : Nat) (summary : CallMemory.Summary) (outputs : List Lease)
    (valid : ({summary with outputs := outputs.map (cap delta)}).valid = true) :
    ({summary with outputs := outputs}).valid = true := by
  simp only [CallMemory.Summary.valid, List.map_map, Function.comp_def, cap,
    List.length_map, List.all_map, unique, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at valid ⊢
  obtain ⟨⟨⟨⟨⟨⟨ordered, borrowed⟩, privateKeys⟩, apart⟩, distinct⟩, ready⟩, room⟩ := valid
  refine ⟨⟨⟨⟨⟨⟨ordered, borrowed⟩, privateKeys⟩, apart⟩, distinct⟩, ?_⟩, room⟩
  intro lease member
  exact ⟨(ready lease member).1,
    (Nat.le_max_right delta lease.busyUntil).trans (ready lease member).2⟩

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {original : Interface}
  {protocol : Protocol.State} {events : List Event}

noncomputable def body (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) :
    LocalImplementation timing env (initial original.borrowed)
      (ClockTranslation.protocol delta protocol)
      (original.borrowed.length + original.privateSlots)
      (events.map (SystemPathClock.event delta)) := by
  let moved := Classical.choose (ClockLifetimeContract.run_translated saved.body.execution.lifetime
    delta)
  have result := Classical.choose_spec
    (ClockLifetimeContract.run_translated saved.body.execution.lifetime delta)
  exact {
    ops := saved.body.ops.map (ClockTranslation.operation env delta)
    reifies := SystemPathClock.reifies_shift saved.body.reifies env delta
    execution := {
      memoryAfter := moved
      protocolAfter := ClockTranslation.protocol delta saved.body.execution.protocolAfter
      lifetime := result.1
      protocol := by rw [ClockTranslation.protocol_run, saved.body.execution.protocol]; rfl
      peakBound := result.2.2.1.le.trans saved.body.execution.peakBound } }

theorem body_normalized (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) :
    LifetimeReadiness.normalize delta (body delta saved).execution.memoryAfter =
      LifetimeReadiness.normalize delta
        (ClockTranslation.memory delta saved.body.execution.memoryAfter) :=
  (Classical.choose_spec
    (ClockLifetimeContract.run_translated saved.body.execution.lifetime delta)).2.1

noncomputable def implementation (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) :
    Implementation timing env (VerifiedResources.factoryDemand factories) (interface delta original)
      (ClockTranslation.protocol delta protocol) (events.map (SystemPathClock.event delta)) := by
  refine {
    body := GuardedCallClock.body (original := original) delta saved
    services := ?_
    footprint := ?_
    noBorrowedRelease := ?_
    validReturn := ?_ }
  ·
    change GadgetServices.check timing env (VerifiedResources.factoryDemand factories)
      (ClockTranslation.reservation delta original.reservation)
      (saved.body.ops.map (ClockTranslation.operation env delta)) = true
    rw [ClockTranslation.check_shift]
    exact saved.services
  ·
    simpa only [body, interface, Interface.footprint, List.all_map, Function.comp_def,
      LifetimeFrame.touched, LifetimeFrame.opened, ClockTranslation.allocation,
      ClockTranslation.workspace, ClockTranslation.used, ClockTranslation.released]
      using saved.footprint
  ·
    simpa only [body, interface, List.all_map, Function.comp_def, ClockTranslation.released]
      using saved.noBorrowedRelease
  ·
    have normalized := retained_normalized delta original.borrowed (body_normalized delta saved)
    apply valid_uncap delta ((interface delta original).summary [])
      (retained original.borrowed (body delta saved).execution.memoryAfter)
    change ((interface delta original).summary
      ((retained original.borrowed (body delta saved).execution.memoryAfter).map
        (cap delta))).valid = true
    rw [normalized]
    change (ClockTranslation.frameSummary delta saved.summary).valid = true
    rw [ClockTranslation.summary_valid]
    exact saved.validReturn

theorem unchanged_resources (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) :
    (implementation delta saved).summary.borrowed = saved.summary.borrowed ∧
    (implementation delta saved).summary.privateKeys = saved.summary.privateKeys ∧
    (implementation delta saved).summary.privateSlots = saved.summary.privateSlots ∧
    (implementation delta saved).group.reservation.profile = saved.group.reservation.profile ∧
    (implementation delta saved).body.execution.memoryAfter.peak =
      saved.body.execution.memoryAfter.peak := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact (Classical.choose_spec
    (ClockLifetimeContract.run_translated saved.body.execution.lifetime delta)).2.2.1

theorem returned_keys (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) :
    (implementation delta saved).summary.outputs.map Lease.key =
      saved.summary.outputs.map Lease.key :=
  by
    have result := congrArg (List.map Lease.key)
      (retained_normalized delta original.borrowed (body_normalized delta saved))
    simpa only [List.map_map, Function.comp_def, cap, ClockTranslation.lease] using result

theorem returned_count (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) :
    (implementation delta saved).summary.outputs.length = saved.summary.outputs.length := by
  simpa only [List.length_map] using congrArg List.length (returned_keys delta saved)

theorem all_service_loads (delta : Nat)
    (saved : Implementation timing env (VerifiedResources.factoryDemand factories)
      original protocol events) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing env (implementation delta saved).body.ops)
      (time + delta) =
    Laws.loadAt (MachineContract.weight timing env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing env saved.body.ops) time :=
  ClockTranslation.load_shift timing env delta factories axis saved.body.ops time

#verify_clean retained_normalized
#verify_clean valid_uncap
#verify_clean implementation
#verify_clean unchanged_resources
#verify_clean returned_keys
#verify_clean returned_count
#verify_clean all_service_loads

end FormalRV.QParamSpecSys.GuardedCallClock
