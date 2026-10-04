import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryClock
import FormalRV.QParamSpecSys.Guarded.GuardedNamedClock
import FormalRV.QParamSpecSys.Guarded.GuardedNamedTransport

/-! Recursive clock transport retains every actual source call and its own child receipt.
The rule follows the existing proof constructors through guards, loops and arbitrary finite
nesting. It neither expands a callee at the caller nor replaces a call with primitive evidence.
-/
namespace FormalRV.QParamSpecSys.GuardedHierarchyClock

open FormalRV.System.SysProg Materialize SystemInstrumentTrace
open GuardedBoundaryAssembly GuardedBoundaryHierarchy GuardedCallInterface
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem layout {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications}
    {factories : List VerifiedResources.FactoryFootprint} {fuel offset : Nat} {program : SysProg}
    {trace : List Event} {entries : List (Entry timing (envOf globals)
      (VerifiedResources.factoryDemand factories))}
    (source : Layout timing gadgets globals specs (VerifiedResources.factoryDemand factories)
      fuel locals offset program trace entries) (delta : Nat) :
    Layout timing gadgets globals specs (VerifiedResources.factoryDemand factories)
      fuel locals (offset + delta) program (trace.map (SystemPathClock.event delta))
      (entries.map (GuardedBoundaryClock.entry delta)) := by
  induction source using Layout.rec
      (motive_2 := fun fuel locals offset binder first step body indices events entries _ ↦
        Trips timing gadgets globals specs (VerifiedResources.factoryDemand factories)
          fuel locals (offset + delta) binder first step body indices
          (events.map (SystemPathClock.event delta))
          (entries.map (GuardedBoundaryClock.entry delta))) with
  | skip => exact .skip
  | skipped closed => exact .skipped closed
  | nil => exact .nil
  | primitive closed =>
      simpa only [List.map_cons, List.map_nil, GuardedBoundaryClock.entry,
        SystemPathClock.event, MixedPlanClock.instantiate] using
        Layout.primitive (offset := _ + delta) closed
  | sequence _ _ first second =>
      simpa only [List.map_append] using Layout.sequence first second
  | cons _ _ first second =>
      simp only [List.map_append]
      apply Trips.cons ?_ second
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using first
  | taken closed _ child => exact .taken closed child
  | loop closed _ children => exact .loop closed children
  | @call fuel locals offset name args time trace protocol named impl returned children
      source receipt child =>
      have shiftedSource : Layout timing gadgets globals specs
          (VerifiedResources.factoryDemand factories) fuel
          (SourceCompletion.arguments globals locals named.gadget args)
          (SourceCompletion.start globals locals (offset + delta) time) named.gadget.body
          (trace.map (SystemPathClock.event delta))
          (GuardedBoundaryClock.block children delta).entries := by
        simpa only [GuardedBoundaryClock.block, SourceCompletion.start,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using child
      exact .call (GuardedNamedClock.shift named delta)
        (GuardedCallClock.implementation delta impl)
        ((GuardedCallClock.returned_count delta impl).trans returned)
        (GuardedBoundaryClock.block children delta) shiftedSource
        (GuardedBoundaryClock.receipt receipt delta)

theorem family {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
    {specs : ParametricCallAssembly.Specifications}
    {factories : List VerifiedResources.FactoryFootprint} {fuel offset : Nat}
    {name : String} {args : List QEC.Parametric.IdxExpr} {time : Time}
    (named : GuardedNamedInterface.Certificate gadgets globals locals specs
      fuel offset name args time)
    (saved : GuardedNamedTransport.Family (timing := timing)
      (extra := VerifiedResources.factoryDemand factories) named) (delta : Nat) :
    GuardedNamedTransport.Family (timing := timing)
      (extra := VerifiedResources.factoryDemand factories)
      (GuardedNamedClock.shift named delta) := by
  intro trace allowed
  rw [GuardedNamedClock.source_language] at allowed
  obtain ⟨original, permitted, rfl⟩ := allowed
  obtain ⟨protocol, impl, returned, children, source, ⟨receipt⟩⟩ := saved original permitted
  refine ⟨ClockTranslation.protocol delta protocol, GuardedCallClock.implementation delta impl,
    (GuardedCallClock.returned_count delta impl).trans returned,
    GuardedBoundaryClock.block children delta, ?_,
    ⟨GuardedBoundaryClock.receipt receipt delta⟩⟩
  simpa only [GuardedBoundaryClock.block, SourceCompletion.start,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using layout source delta

#verify_clean layout
#verify_clean family

end FormalRV.QParamSpecSys.GuardedHierarchyClock
