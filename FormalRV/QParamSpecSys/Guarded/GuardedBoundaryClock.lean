import FormalRV.QParamSpecSys.Guarded.GuardedClockReturns
import FormalRV.QParamSpecSys.CallLeases.CallMemoryClock
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryParents
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveReservationTransport
import FormalRV.QParamSpecSys.Services.ReservationAdmissionClock

/-! Shift complete opaque boundary blocks and their parent/caller admission proofs. Every
primitive and full call reservation moves together; borrowed ports and idle private slots
remain charged once at each boundary. Memory and service interpreters are not rerun.
-/
namespace FormalRV.QParamSpecSys.GuardedBoundaryClock

open FormalRV.System.SysProg Lifetimes GadgetServices GuardedCallInterface
open SystemInstrumentTrace GuardedBoundaryAssembly GuardedBoundaryParents
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint}

noncomputable def entry (delta : Nat) :
    Entry timing env (VerifiedResources.factoryDemand factories) →
      Entry timing env (VerifiedResources.factoryDemand factories)
  | .primitive op => .primitive (ClockTranslation.operation env delta op)
  | .call impl => .call (GuardedCallClock.implementation delta impl)

theorem group (delta : Nat) (item : Entry timing env (VerifiedResources.factoryDemand factories)) :
    (entry delta item).group = ClockTranslation.group delta item.group := by
  cases item with
  | primitive op =>
      simp only [entry, Entry.group, PrimitiveServiceGroups.group, ClockTranslation.group]
      congr 1
      exact PrimitiveReservationTransport.clock timing env factories delta op
  | call impl => rfl

theorem action (delta : Nat) (item : Entry timing env (VerifiedResources.factoryDemand factories)) :
    (entry delta item).action = CallMemoryClock.action env delta item.action := by
  cases item with
  | primitive op => rfl
  | call impl =>
      simp only [entry, Entry.action, CallMemoryClock.action, GuardedClockReturns.exact_summary]

theorem footprint (delta : Nat)
    (item : Entry timing env (VerifiedResources.factoryDemand factories)) :
    GuardedBoundaryParents.footprint (entry delta item) =
      GuardedBoundaryParents.footprint item := by
  cases item with
  | primitive op => rfl
  | call impl => rfl

noncomputable def block {trace : List Event}
    (saved : Block timing env (VerifiedResources.factoryDemand factories) trace) (delta : Nat) :
    Block timing env (VerifiedResources.factoryDemand factories)
      (trace.map (SystemPathClock.event delta)) where
  entries := saved.entries.map (entry delta)
  reifies := by
    have moved := SystemPathClock.reifies_shift saved.exact env delta
    simpa only [Block.ops, Block.groups, List.flatMap_map, group, ClockTranslation.group,
      List.map_flatMap] using moved

theorem groups {trace : List Event}
    (saved : Block timing env (VerifiedResources.factoryDemand factories) trace) (delta : Nat) :
    (block saved delta).groups = saved.groups.map (ClockTranslation.group delta) := by
  simp only [Block.groups, block, List.map_map, Function.comp_def, group]

theorem actions {trace : List Event}
    (saved : Block timing env (VerifiedResources.factoryDemand factories) trace) (delta : Nat) :
    (block saved delta).actions = saved.actions.map (CallMemoryClock.action env delta) := by
  simp only [Block.actions, block, List.map_map, Function.comp_def, action]

theorem fits (delta : Nat)
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (capacity : MachineContract.Axis → Nat) :
    ReservationAdmission.fits (items.map (ClockTranslation.group delta)) capacity =
      ReservationAdmission.fits items capacity :=
  ReservationAdmissionClock.fits delta items capacity

theorem parent_fits (delta : Nat)
    (items : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (parent : Reservation) :
    ReservationAdmission.parentFits (items.map (ClockTranslation.group delta))
      (ClockTranslation.reservation delta parent) =
        ReservationAdmission.parentFits items parent :=
  ReservationAdmissionClock.parent_fits delta items parent

noncomputable def memory {trace : List Event}
    (saved : Block timing env (VerifiedResources.factoryDemand factories) trace)
    {inputs : List Key} (proof : CallMemory.Certificate timing env saved.actions inputs)
    (delta : Nat) : CallMemory.Certificate timing env (block saved delta).actions inputs where
  final := (CallMemoryClock.certificate proof delta).final
  executed := by rw [actions]; exact (CallMemoryClock.certificate proof delta).executed
  uniqueInputs := proof.uniqueInputs
  closed := (CallMemoryClock.certificate proof delta).closed

noncomputable def receipt {trace : List Event} {interface : Interface} {protocol : Protocol.State}
    {children : Block timing env (VerifiedResources.factoryDemand factories) trace}
    {impl : Implementation timing env (VerifiedResources.factoryDemand factories)
      interface protocol trace} (saved : Receipt children impl) (delta : Nat) :
    Receipt (block children delta) (GuardedCallClock.implementation delta impl) where
  memory := memory children saved.memory delta
  peak := by rw [memory, CallMemoryClock.peak]; exact saved.peak
  services := by
    change ReservationAdmission.parentFits (block children delta).groups
      (ClockTranslation.reservation delta interface.reservation) = true
    rw [groups, parent_fits]
    exact saved.services
  contained := by
    simpa only [inside, block, List.all_map, Function.comp_def, footprint,
      GuardedCallClock.interface,
      Interface.footprint] using saved.contained
  returned := by
    have equal := congrArg (List.filter (fun key ↦ !interface.borrowed.contains key))
      (CallMemoryClock.returned_keys saved.memory delta)
    have retainedKeys :
        (CallLifetimeContract.retained interface.borrowed
          (CallMemoryClock.certificate saved.memory delta).final.outside).map Lease.key =
        (CallLifetimeContract.retained interface.borrowed saved.memory.final.outside).map
          Lease.key := by
      simpa only [CallLifetimeContract.retained, List.filter_map, Function.comp_def] using equal
    change ((CallLifetimeContract.retained interface.borrowed
      (CallMemoryClock.certificate saved.memory delta).final.outside).map Lease.key).Perm _
    rw [retainedKeys, GuardedCallClock.returned_keys]
    exact saved.returned

noncomputable def admission {trace : List Event}
    {source : Block timing env (VerifiedResources.factoryDemand factories) trace}
    {inputs : List Key} {supply : MachineContract.Supply} {bound finish : Nat}
    (saved : Admission source inputs supply bound finish) (delta : Nat) :
    Admission (block source delta) inputs supply bound (finish + delta) where
  memory := memory source saved.memory delta
  peak := by rw [memory, CallMemoryClock.peak]; exact saved.peak
  qubits := saved.qubits
  services := by rw [groups, fits]; exact saved.services
  windows := by
    simpa only [groups, List.all_map, Function.comp_def, ClockTranslation.group,
      ClockTranslation.reservation,
      Nat.add_le_add_iff_right] using saved.windows

#verify_clean group
#verify_clean action
#verify_clean block
#verify_clean fits
#verify_clean parent_fits
#verify_clean receipt
#verify_clean admission

end FormalRV.QParamSpecSys.GuardedBoundaryClock
