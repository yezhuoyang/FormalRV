import FormalRV.QParamSpecSys.SourceAssembly.MixedPlanDeterminism
import FormalRV.QParamSpecSys.Composition.ClockTranslation
import FormalRV.QParamSpecSys.Core.OrderingTransport

/-! Rebase a certified nested source plan to any later absolute epoch. Source bindings, loop
trips and call scopes stay fixed; every instruction and return shifts together. This supplies
the indexed source-layout proof without rerunning the source builder or its closure checks.
-/
namespace FormalRV.QParamSpecSys.MixedPlanClock
open FormalRV.System.SysProg MixedSourcePlan Materialize
set_option autoImplicit false
set_option maxHeartbeats 2000000

def tree (env : String → Nat) (delta : Nat) : Tree → Tree
  | .empty => .empty
  | .primitive op => .primitive (ClockTranslation.operation env delta op)
  | .sequence a b => .sequence (tree env delta a) (tree env delta b)
  | .invoke name start finish body =>
      .invoke name (start + delta) (finish + delta) (tree env delta body)

theorem instantiate (env : String → Nat) (bindings : Bindings) (offset delta : Nat) (op : SysOp) :
    ClockTranslation.operation env delta (instantiateOp bindings offset op) =
      instantiateOp bindings (offset + delta) op := by
  simp [ClockTranslation.operation, instantiateOp, Time.toNs,
    nexpr_eval, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem layout {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg} {plan : Tree}
    (proof : Layout gadgets globals locals active offset program plan) (delta : Nat) :
    Layout gadgets globals locals active (offset + delta) program
      (tree (envOf globals) delta plan) := by
  induction proof using Layout.rec
      (motive_2 := fun locals active offset binder first step body indices plan _ ↦
        Trips gadgets globals locals active (offset + delta) binder first step body indices
          (tree (envOf globals) delta plan)) with
  | skip => exact .skip
  | op closed => simpa only [tree, instantiate] using Layout.op (offset := _ + delta) closed
  | seq _ _ left right => exact .seq left right
  | loop closed _ trips => exact .loop closed trips
  | @call locals active offset name args time gadget plan fresh found closed spanClosed _ child =>
    simpa only [tree, SourceCompletion.start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using Layout.call (offset := offset + delta) fresh found closed spanClosed
        (by simpa only [SourceCompletion.start, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using child)
  | nil => exact .nil
  | cons _ _ head tail =>
    apply Trips.cons ?_ tail
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using head

/-- Reuse the original source proof at a new epoch, without a fuel or expansion premise. -/
def block {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg}
    (source : Block gadgets globals locals active offset program) (delta : Nat) :
    Block gadgets globals locals active (offset + delta) program :=
  ⟨tree (envOf globals) delta source.tree, layout source.layout delta⟩

/-- Any independently built plan at the new epoch agrees, including its call boundaries. -/
theorem agrees {gadgets : List SysGadget} {globals locals : Bindings} {active : List String}
    {offset : Nat} {program : SysProg}
    (source : Block gadgets globals locals active offset program) (delta : Nat)
    (target : Block gadgets globals locals active (offset + delta) program) :
    target.tree = tree (envOf globals) delta source.tree :=
  layout_unique target.layout (block source delta).layout

theorem operations (env : String → Nat) (delta : Nat) (source : Tree) :
    (tree env delta source).ops = source.ops.map (ClockTranslation.operation env delta) := by
  induction source with
  | empty => rfl
  | primitive op => rfl
  | sequence a b ia ib => simp only [tree, Tree.ops, List.map_append, ia, ib]
  | invoke name start finish body ih => exact ih

theorem physical_order (env : String → Nat) (delta : Nat) (source : List SysOp) :
    StableSort.byTime (fun op ↦ op.startAt.toNs env)
      (source.map (ClockTranslation.operation env delta)) =
    (StableSort.byTime (fun op ↦ op.startAt.toNs env) source).map
      (ClockTranslation.operation env delta) := by
  rw [StableSort.byTime_eq, StableSort.byTime_eq]
  symm
  apply List.map_insertionSort
  intro a _ b _
  simp only [ClockTranslation.start, Nat.add_le_add_iff_right]

def event (env : String → Nat) (delta : Nat) : Event → Event
  | .primitive op => .primitive (ClockTranslation.operation env delta op)
  | .enter path name start finish => .enter path name (start + delta) (finish + delta)
  | .leave path name start finish => .leave path name (start + delta) (finish + delta)

@[simp] theorem event_time (env : String → Nat) (delta : Nat) (source : Event) :
    (event env delta source).time env = source.time env + delta := by
  cases source <;> rfl

def ranked (env : String → Nat) (delta : Nat) (source : Nat × Event) : Nat × Event :=
  (source.1, event env delta source.2)

theorem ordered (env : String → Nat) (delta : Nat) (source : List (Nat × Event)) :
    StableSort.byTimeRank (fun item ↦ item.2.time env) Prod.fst
      (source.map (ranked env delta)) =
    (StableSort.byTimeRank (fun item ↦ item.2.time env) Prod.fst source).map
      (ranked env delta) := by
  rw [StableSort.byTimeRank_eq, StableSort.byTimeRank_eq]
  symm
  apply List.map_insertionSort
  intro a _ b _
  simp only [ranked, event_time, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

theorem scheduleAt (env : String → Nat) (delta : Nat) (source : Tree) (path : Scope) :
    (tree env delta source).scheduleAt env path =
      (source.scheduleAt env path).map (ranked env delta) := by
  induction source generalizing path with
  | empty => rfl
  | primitive op => rfl
  | sequence a b ia ib =>
    simp only [tree, Tree.scheduleAt, ia, ib, ← List.map_append, ordered]
  | invoke name start finish body ih =>
    simp only [tree, Tree.scheduleAt, ih, List.map_append, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, ranked, event_time,
      Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    simp only [event, Event.time, Nat.add_right_cancel_iff]
    rfl

theorem schedule (env : String → Nat) (delta : Nat) (source : Tree) :
    (tree env delta source).schedule env = (source.schedule env).map (event env delta) := by
  simp only [Tree.schedule, scheduleAt, List.map_map, ranked, Function.comp_def]

#verify_clean instantiate
#verify_clean layout
#verify_clean block
#verify_clean agrees
#verify_clean operations
#verify_clean physical_order
#verify_clean ordered
#verify_clean scheduleAt
#verify_clean schedule
end FormalRV.QParamSpecSys.MixedPlanClock
