import FormalRV.Examples.GuardedNamedPorts.Epoch
import FormalRV.QParamSpecSys.Guarded.GuardedEpochResources

/-! Connect the actual delayed source syntax to transported recursive boundary entries.
Only the three caller primitives and call expression are reconstructed; the saved callee
derivation, implementation and all descendant receipts remain behind its boundary.
-/
namespace FormalRV.Examples.GuardedNamedPorts.EpochSource

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open Opaque Hierarchy
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def moved (slow : Bool) (op : SysOp) :=
  ClockTranslation.operation (env slow) (Clock.epoch slow) op

def actualEvents (slow a b : Bool) : List Event :=
  [⟨env slow, 0, moved slow rootMeasure⟩] ++
    ([⟨env slow, 0, moved slow (rootDecode slow)⟩] ++
      ([⟨env slow, 0, moved slow (rootPulse slow)⟩] ++
        (localEvents slow a b).map (SystemPathClock.event (Clock.epoch slow))))

theorem root_shape (slow : Bool) : (Clock.epochFile slow).body =
    .seq (.op (moved slow rootMeasure))
      (.seq (.op (moved slow (rootDecode slow)))
        (.seq (.op (moved slow (rootPulse slow)))
          (.call "batch" [.lit 1, .lit 0, .lit 2]
            ⟨.lit (startNs slow + Clock.epoch slow), .ns⟩))) := by
  cases slow <;> decide +kernel

theorem source_choices (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (Clock.epochFile slow).gadgets
      (Clock.epochFile slow).witness 2 (envOf (Clock.epochFile slow).witness) 0
      (Clock.epochFile slow).body trace) :
    ∃ a b, trace = actualEvents slow a b := by
  cases slow
  all_goals
    rcases allowed with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨first, _, left, tail, rfl⟩
    rcases tail with ⟨second, _, right, rfl, rfl⟩
    rcases left with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals rcases right with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals first
    | exact ⟨false, false, rfl⟩
    | exact ⟨false, true, rfl⟩
    | exact ⟨true, false, rfl⟩
    | exact ⟨true, true, rfl⟩

theorem source_hierarchy (slow a b : Bool) :
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (Clock.epochFile slow).body
      (actualEvents slow a b)
      (GuardedBoundaryClock.block (block slow a b) (Clock.epoch slow)).entries := by
  have invoked := GuardedBoundaryHierarchy.Layout.call (parent slow)
    (implementation slow a b) (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (parentChildren slow a b) (by
      simpa only [SourceCompletion.start, Time.toNs, nexpr_eval,
        Nat.zero_add] using parent_source slow a b) (parentReceipt slow a b)
  have shifted := GuardedHierarchyClock.layout invoked (Clock.epoch slow)
  have rebound := GuardedExactRebinding.layout (target := []) (nextOffset := 0)
    (nextArgs := [.lit 1, .lit 0, .lit 2])
    (nextTime := ⟨.lit (startNs slow + Clock.epoch slow), .ns⟩) shifted
    (by cases slow <;> decide +kernel)
    (by cases slow <;> decide +kernel)
    (by cases slow <;> decide +kernel)
  change GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
    (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (Clock.epochFile slow).body
    (actualEvents slow a b)
    ((block slow a b).entries.map (GuardedBoundaryClock.entry (Clock.epoch slow)))
  rw [root_shape, actualEvents, Hierarchy.root_entries_shape]
  cases slow <;> cases a <;> cases b
  all_goals
    exact .sequence (.primitive (by decide +kernel))
      (.sequence (.primitive (by decide +kernel))
        (.sequence (.primitive (by decide +kernel)) rebound))

#verify_clean root_shape
#verify_clean source_choices
#verify_clean source_hierarchy

end FormalRV.Examples.GuardedNamedPorts.EpochSource
