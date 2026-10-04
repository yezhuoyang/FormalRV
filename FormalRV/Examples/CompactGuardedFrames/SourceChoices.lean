import FormalRV.Examples.CompactGuardedFrames.Services
import FormalRV.Examples.CompactGuardedFrames.LaneState
import FormalRV.QParamSpecSys.Instrument.SystemPathChoice

/-! Every path of the actual source determines one pair of local guard choices per iteration.
The same occurrences reify exactly and may be regrouped into the two independently proved lanes.
Choice reconstruction is inductive and never enumerates combinations of branches.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SourceChoices
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace CellResources
open SourceSSA (Variant period delay)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def rowEvents (variant : Variant) (n i : Nat) (choice : Bool × Bool) : List Event :=
  events n 0 (2 * i) (i * period variant) choice.1 ++
    events n 1 (2 * i + 1) (i * period variant + delay variant) choice.2
def rowOps (variant : Variant) (i : Nat) (choice : Bool × Bool) : List SysOp :=
  ops 0 (2 * i) (i * period variant) choice.1 ++
    ops 1 (2 * i + 1) (i * period variant + delay variant) choice.2
def raw (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) : List SysOp :=
  (List.range n).flatMap (fun i ↦ rowOps variant i (choices i))

theorem every_path (variant : Variant) (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    ∃ choices : Nat → Bool × Bool,
      trace = (List.range n).flatMap (fun i ↦ rowEvents variant n i (choices i)) := by
  rw [Services.source_paths] at permitted
  apply SystemPathChoice.trips (Services.batch variant n) (rowEvents variant n) ?_
    (List.range n) List.nodup_range trace permitted
  rintro i trace ⟨a, b, first, second, rfl⟩
  obtain ⟨left, rfl⟩ := paths_exact n 0 (2 * i) (i * period variant) a first
  obtain ⟨right, rfl⟩ := paths_exact n 1 (2 * i + 1)
    (i * period variant + delay variant) b second
  exact ⟨(left, right), rfl⟩

theorem reified (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) :
    Reifies ((List.range n).flatMap (fun i ↦ rowEvents variant n i (choices i)))
      (raw variant n choices) := by
  apply SystemPotentialSSA.reifies_flatMap
  intro i _
  exact reifies_append (CellResources.reifies n 0 (2 * i) _ _)
    (CellResources.reifies n 1 (2 * i + 1) _ _)

theorem separated (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) :
    (LaneState.scheduled variant 0 0 n (fun i ↦ (choices i).1) ++
      LaneState.scheduled variant 1 (delay variant) n (fun i ↦ (choices i).2)).Perm
      (raw variant n choices) := by
  simpa only [LaneState.scheduled, raw, rowOps, Nat.add_zero, Nat.zero_add, Nat.add_comm]
    using List.flatMap_append_perm (List.range n)
      (fun i ↦ ops 0 (2 * i) (i * period variant) (choices i).1)
      (fun i ↦ ops 1 (2 * i + 1) (i * period variant + delay variant) (choices i).2)

theorem cell_path (n q slot time : Nat) (chosen : Bool) :
    language n q slot time (events n q slot time chosen) := by
  cases chosen
  · exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, Or.inl rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
      Or.inr ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem permitted (variant : Variant) (n : Nat) (choices : Nat → Bool × Bool) :
    SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body
      ((List.range n).flatMap (fun i ↦ rowEvents variant n i (choices i))) := by
  rw [Services.source_paths]
  have rows (indices : List Nat) : SystemInstrumentPaths.trips (Services.batch variant n) indices
      (indices.flatMap (fun i ↦ rowEvents variant n i (choices i))) := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
        exact ⟨_, _, ⟨_, _, cell_path n 0 (2 * i) _ _,
          cell_path n 1 (2 * i + 1) _ _, rfl⟩, ih, rfl⟩
  exact rows (List.range n)

#verify_clean every_path
#verify_clean reified
#verify_clean separated
#verify_clean cell_path
#verify_clean permitted
end FormalRV.Examples.CompactGuardedFrames.SourceChoices
