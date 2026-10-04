import FormalRV.QParamSpecSys.CallContracts.LocalContractClock
import FormalRV.QParamSpecSys.Services.ReservationAdmissionClock
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionTransport

/-! Transport canonical source-service blocks to a later epoch. Every nested source call,
named contract, exact private return and registry entry is preserved. This is clock transport
of existing evidence, not a new source checker or a flattened replacement for opaque calls.
-/
namespace FormalRV.QParamSpecSys.SourceServicesClock
open FormalRV.System.SysProg Materialize SourceServices GadgetServices ReservationAdmission
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
  {active : List String} {offset : Nat} {program : SysProg}

noncomputable def entry {group : CertifiedGroup timing (envOf globals)
    (VerifiedResources.factoryDemand factories)} {action : CallMemory.Action}
    (saved : EntryEvidence timing globals fields (VerifiedResources.factoryDemand factories)
      group action) (delta : Nat) :
    EntryEvidence timing globals fields (VerifiedResources.factoryDemand factories)
      (ClockTranslation.group delta group)
      (CallMemoryClock.action (envOf globals) delta action) := by
  cases saved with
  | primitive op actual =>
      exact .primitive _ _ (by simp only [ClockTranslation.group, actual, List.map_cons,
        List.map_nil])
  | call name actions storage memory physical =>
      rw [CallMemoryClock.action, ← LocalContractClock.summary storage memory delta]
      exact .call (ClockTranslation.group delta group) name
        (actions.map (CallMemoryClock.action (envOf globals) delta))
        (ClockLifetimeContract.shift storage delta) (LocalContractClock.memory memory delta)
        (by rw [ClockLifetimeContract.shift_peak, LocalContractClock.memory_peak]; exact physical)

noncomputable def registry
    {groups : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Registry timing globals fields (VerifiedResources.factoryDemand factories)
      groups actions) (delta : Nat) :
    Registry timing globals fields (VerifiedResources.factoryDemand factories)
      (groups.map (ClockTranslation.group delta))
      (actions.map (CallMemoryClock.action (envOf globals) delta)) := by
  induction saved with
  | nil => exact .nil
  | cons first _ rest => exact .cons (entry first delta) rest

theorem start_shift (globals locals : Bindings) (offset delta : Nat) (time : Time) :
    SourceCompletion.start globals locals (offset + delta) time =
      SourceCompletion.start globals locals offset time + delta :=
  SourceCompletionTransport.start_time globals locals offset delta time

private theorem call_at {name : String} {args : List QEC.Parametric.IdxExpr} {time : Time}
    {gadget : SysGadget} {actions : List CallMemory.Action}
    {children : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {group : CertifiedGroup timing (envOf globals) (VerifiedResources.factoryDemand factories)}
    {start finish : Nat}
    (fresh : active.contains name = false)
    (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (closed : (args.length == gadget.formals.length &&
      args.all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true)
    (body : Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals offset time) gadget.body children actions)
    (named : GadgetServiceSpec.readProfile fields name = some group.reservation.profile)
    (begins : start = SourceCompletion.start globals locals offset time)
    (ends : finish = SourceCompletion.start globals locals offset time +
      SourceCompletion.span globals locals gadget args)
    (startEq : group.reservation.startNs = start) (finishEq : group.reservation.finishNs = finish)
    (exactOps : group.ops = children.flatMap CertifiedGroup.ops)
    (fits : parentFits children group.reservation = true)
    (storage : CallLifetimeContract.Certificate timing (envOf globals) fields name
      start finish group.ops)
    (memory : CallMemory.Certificate timing (envOf globals) actions
      (localInputs (envOf globals) group.ops))
    (bound : memory.final.peak ≤ storage.budget.qubits)
    (physical : storage.ledger.peak ≤ memory.final.peak)
    (returns : (memory.final.outside.live.map Lifetimes.Lease.key).Perm
      (storage.ledger.live.map Lifetimes.Lease.key)) :
    Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset (.call name args time) [group]
      [.call (memorySummary storage memory)] := by
  subst start
  subst finish
  exact .call fresh found closed body named startEq finishEq exactOps fits storage memory
    bound physical returns

theorem layout {groups : Groups timing globals (VerifiedResources.factoryDemand factories)}
    {actions : List CallMemory.Action}
    (saved : Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program groups actions) (delta : Nat) :
    Layout timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active (offset + delta) program (groups.map (ClockTranslation.group delta))
      (actions.map (CallMemoryClock.action (envOf globals) delta)) := by
  induction saved using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices groups actions _ ↦
        Trips timing gadgets globals fields (VerifiedResources.factoryDemand factories)
          locals active (offset + delta) binder first step body indices
          (groups.map (ClockTranslation.group delta))
          (actions.map (CallMemoryClock.action (envOf globals) delta))) with
  | skip => exact .skip
  | nil => exact .nil
  | op closed actual =>
      simp only [List.map_cons, List.map_nil, CallMemoryClock.action,
        MixedPlanClock.instantiate]
      exact .op closed (by simp only [ClockTranslation.group, actual, List.map_cons,
        List.map_nil, MixedPlanClock.instantiate])
  | seq _ _ first second => simpa only [List.map_append] using Layout.seq first second
  | loop closed _ children => exact .loop closed children
  | cons _ _ first second =>
      simp only [List.map_append]
      apply Trips.cons ?_ second
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using first
  | @call locals active offset name args time gadget actions children group fresh found closed
      body named start finish exactOps fits storage memory bound physical returns child =>
      simp only [List.map_cons, List.map_nil, CallMemoryClock.action]
      rw [← LocalContractClock.summary storage memory delta]
      apply call_at (group := ClockTranslation.group delta group)
        (start := SourceCompletion.start globals locals offset time + delta)
        (finish := (SourceCompletion.start globals locals offset time +
          SourceCompletion.span globals locals gadget args) + delta) fresh found closed
        (by simpa only [start_shift] using child) named
        (start_shift globals locals offset delta time).symm
        (by simp only [SourceCompletion.start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
        (by change group.reservation.startNs + delta = _; rw [start])
        (by change group.reservation.finishNs + delta = _; rw [finish])
        (by simp only [ClockTranslation.group, exactOps, List.flatMap_map, List.map_flatMap])
        (by change parentFits (children.map (ClockTranslation.group delta))
              (ClockTranslation.reservation delta group.reservation) = true
            rw [ReservationAdmissionClock.parent_fits]; exact fits)
        (ClockLifetimeContract.shift storage delta) (LocalContractClock.memory memory delta)
      · rw [LocalContractClock.memory_peak]; exact bound
      · rw [LocalContractClock.memory_peak, ClockLifetimeContract.shift_peak]; exact physical
      · rw [LocalContractClock.memory_keys, ClockLifetimeContract.shift_keys]; exact returns

noncomputable def block
    (saved : Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active offset program) (delta : Nat) :
    Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      locals active (offset + delta) program where
  groups := saved.groups.map (ClockTranslation.group delta)
  actions := saved.actions.map (CallMemoryClock.action (envOf globals) delta)
  layout := layout saved.layout delta
  registry := registry saved.registry delta

#verify_clean entry
#verify_clean registry
#verify_clean start_shift
#verify_clean layout
#verify_clean block

end FormalRV.QParamSpecSys.SourceServicesClock
