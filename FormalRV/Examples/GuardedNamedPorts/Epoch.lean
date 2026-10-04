import FormalRV.Examples.GuardedNamedPorts.Clock
import FormalRV.QParamSpecSys.Guarded.GuardedEpochRegistry

/-! Reuse the complete saved recursive family on the actual delayed source files.
Caller memory and service admission also transport to every later uniform epoch. This
does not infer a whole physical/protocol certificate from boundary admission alone.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Epoch

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly Opaque
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def assembled (slow : Bool) := (GuardedEpochRegistry.assemble [Registry.entry slow] [] 0
  (Clock.epochFile slow).body).get (by cases slow <;> decide +kernel)

theorem automatic_hierarchy (slow : Bool) :
    GuardedBoundaryHierarchy.Contract (timing slow) (Clock.epochFile slow).gadgets
      (Clock.epochFile slow).witness (specs slow) (VerifiedResources.factoryDemand [])
      2 [] 0 (Clock.epochFile slow).body := by
  simpa only [(Clock.written_inputs slow).1, (Clock.written_inputs slow).2.1]
    using (assembled slow).hierarchy

theorem every_epoch_family (slow : Bool) (delta : Nat) :
    GuardedNamedTransport.Family (timing := timing slow)
      (extra := VerifiedResources.factoryDemand []) (GuardedNamedClock.shift (parent slow) delta) :=
  GuardedHierarchyClock.family (parent slow) (Registry.saved_family slow) delta

theorem every_epoch_boundaries (slow a b : Bool) (delta : Nat) :
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] delta (file slow).body
      ((events slow a b).map (SystemPathClock.event delta))
      (GuardedBoundaryClock.block (block slow a b) delta).entries := by
  simpa only [Nat.zero_add] using
    GuardedHierarchyClock.layout (Hierarchy.source_hierarchy slow a b) delta

noncomputable def every_epoch_admission (slow a b : Bool) (delta : Nat) :
    Admission (GuardedBoundaryClock.block (block slow a b) delta)
      (VerifiedResources.dataInputs 4) (supply slow) 4 (upperNs slow + delta) :=
  GuardedBoundaryClock.admission (admitted slow a b) delta

theorem later_call_reuses_all_descendants (slow : Bool) :
    (GuardedEpochRegistry.assemble [Registry.entry slow] [] 0
      (.call "batch" [.lit 1, .lit 0, .lit 2]
        ⟨.lit (startNs slow + 1234567), .ns⟩)).isSome = true := by
  cases slow <;> decide +kernel

theorem changed_earlier_or_unbound_refused (slow : Bool) :
    (GuardedEpochRegistry.calls [Registry.entry slow] "batch" [2, 0, 2]
      (startNs slow + Clock.epoch slow)).isNone = true ∧
    (GuardedEpochRegistry.calls [Registry.entry slow] "batch" [1, 0, 2]
      (startNs slow - 1)).isNone = true ∧
    (GuardedEpochRegistry.assemble [Registry.entry slow] [] 0
      (.call "batch" [.lit 1, .var "missing", .lit 2]
        ⟨.lit (startNs slow + Clock.epoch slow), .ns⟩)).isNone = true := by
  cases slow <;> decide +kernel

#verify_clean assembled
#verify_clean automatic_hierarchy
#verify_clean every_epoch_family
#verify_clean every_epoch_boundaries
#verify_clean every_epoch_admission
#verify_clean later_call_reuses_all_descendants
#verify_clean changed_earlier_or_unbound_refused

end FormalRV.Examples.GuardedNamedPorts.Epoch
