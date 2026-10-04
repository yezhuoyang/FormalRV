import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment
import FormalRV.QParamSpecSys.CallLeases.CallMemoryClock

/-! Closed source actions commute with caller-environment changes and clock translation.
This connects a saved local deadline to iteration without evaluating the repeated ledger.
-/
namespace FormalRV.QParamSpecSys.ClosedEnvironmentClock
open FormalRV.System.SysProg Materialize ClosedOperationEnvironment IdentityTransport
set_option autoImplicit false

theorem actions_clock (left right : String → Nat) (delta : Nat)
    (actions : List CallMemory.Action) (closed : actionsClosed actions = true) :
    actions.map (CallMemoryClock.action right delta) =
      actions.map (CallMemoryClock.action left delta) := by
  apply List.map_congr_left
  intro action member
  have localClosed := List.all_eq_true.mp closed action member
  cases action with
  | call summary => rfl
  | primitive op =>
      have start := (image left right op localClosed).start
      simp only [CallMemoryClock.action, ClockTranslation.operation, start]

private theorem image_times (left right : String → Nat)
    {sources targets : List CallMemory.Event}
    (images : List.Forall₂ (EventImage OperandNormalization.identity left right) sources targets) :
    targets.map (CallMemory.Event.time right) = sources.map (CallMemory.Event.time left) := by
  induction images with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, IdentityTransport.event_time _ _ _ head, ih]

theorem event_times (left right : String → Nat) (actions : List CallMemory.Action)
    (closed : actionsClosed actions = true) :
    (CallMemory.unsorted actions).map (CallMemory.Event.time right) =
      (CallMemory.unsorted actions).map (CallMemory.Event.time left) :=
  image_times left right (unsorted_images OperandNormalization.identity left right
    (action_images left right actions closed))

theorem deadline (left right : String → Nat) (actions : List CallMemory.Action)
    (closed : actionsClosed actions = true) (bound : Nat)
    (saved : ∀ event ∈ CallMemory.unsorted actions, event.time left ≤ bound) :
    ∀ event ∈ CallMemory.unsorted actions, event.time right ≤ bound := by
  have equal := congrArg (fun times : List Nat ↦ times.all (fun time ↦ decide (time ≤ bound)))
    (event_times left right actions closed)
  simp only [List.all_map, Function.comp_def] at equal
  have checked : (CallMemory.unsorted actions).all
      (fun event ↦ decide (event.time right ≤ bound)) = true := by
    rw [equal]
    simpa only [List.all_eq_true, decide_eq_true_eq] using saved
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

#verify_clean actions_clock
#verify_clean event_times
#verify_clean deadline

end FormalRV.QParamSpecSys.ClosedEnvironmentClock
