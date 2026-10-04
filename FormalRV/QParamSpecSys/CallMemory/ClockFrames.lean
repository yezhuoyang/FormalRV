import FormalRV.QParamSpecSys.Composition.ClockTranslation
import FormalRV.QParamSpecSys.CallMemory.CallMemory

/-! Translate opaque memory events together with the exact caller state. Private slots remain
reserved until the translated return; no internal idle gap is exposed to the caller.
-/
namespace FormalRV.QParamSpecSys.ClockTranslation
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def frameSummary (delta : Nat) (item : Summary) : Summary :=
  {item with
    start := item.start + delta
    finish := item.finish + delta
    outputs := item.outputs.map (lease delta)}

def frameEntry (delta : Nat) (item : Nat × Summary) : Nat × Summary :=
  (item.1, frameSummary delta item.2)

def frameState (delta : Nat) (state : State) : State :=
  ⟨memory delta state.outside, state.frames.map (frameEntry delta), state.peak⟩

def frameEvent (env : String → Nat) (delta : Nat) : Event → Event
  | .primitive op => .primitive (operation env delta op)
  | .enter id item => .enter id (frameSummary delta item)
  | .leave id item => .leave id (frameSummary delta item)

theorem lease_injective (delta : Nat) : Function.Injective (lease delta) := by
  intro a b equal
  cases a
  cases b
  simpa [lease] using equal

theorem summary_injective (delta : Nat) : Function.Injective (frameSummary delta) := by
  intro a b equal
  have outputs := congrArg Summary.outputs equal
  have sameOutputs := List.map_injective_iff.mpr (lease_injective delta) outputs
  cases a
  cases b
  simp only [frameSummary, Summary.mk.injEq, Nat.add_right_cancel_iff] at equal
  simp only [Summary.mk.injEq]
  exact ⟨equal.1, equal.2.1, equal.2.2.1, equal.2.2.2.1, equal.2.2.2.2.1, sameOutputs⟩

@[simp] theorem summary_equal (delta : Nat) (a b : Summary) :
    frameSummary delta a = frameSummary delta b ↔ a = b := (summary_injective delta).eq_iff

@[simp] theorem summary_valid (delta : Nat) (item : Summary) :
    (frameSummary delta item).valid = item.valid := by
  apply Bool.eq_iff_iff.mpr
  simp [Summary.valid, frameSummary, lease, List.all_eq_true, Function.comp_def, List.map_map]

@[simp] theorem unprotected_shift (delta : Nat) (state : State) (keys : List Lifetimes.Key) :
    unprotected (frameState delta state) keys = unprotected state keys := by
  simp [unprotected, frameState, frameEntry, frameSummary, Summary.footprint, Function.comp_def]
  rfl

@[simp] theorem demand_shift (delta : Nat) (state : State) :
    demand (frameState delta state) = demand state := by
  simp [demand, frameState, memory, frameEntry, frameSummary, List.map_map, Function.comp_def]

@[simp] theorem available_function (delta time : Nat) (state : Lifetimes.Ledger) :
    Lifetimes.available (memory delta state) (time + delta) = Lifetimes.available state time := by
  funext key
  exact available delta time state key

theorem frame_transition (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : State) (event : Event) :
    transition timing env (frameState delta state) (frameEvent env delta event) =
      (transition timing env state event).map
        (fun result ↦ (memory delta result.1, result.2.map (frameEntry delta))) := by
  cases event with
  | primitive op =>
    have touched : LifetimeFrame.touched env (operation env delta op) =
        LifetimeFrame.touched env op := rfl
    simp only [frameEvent, transition, touched, unprotected_shift]
    cases guard : unprotected state (LifetimeFrame.touched env op) <;>
      cases ran : Lifetimes.step timing env state.outside op <;>
      simp [guard, frameState, memory_step, ran]
  | enter id item =>
    simp only [frameEvent, transition, frameState, List.any_map, Function.comp_def,
      frameEntry, Prod.mk.injEq, summary_equal, summary_valid]
    simp [frameSummary, memory, lease, Summary.footprint, unprotected, frameEntry,
      Function.comp_def, List.map_map, List.filter_map, apply_ite, Lifetimes.available]
    split <;> simp_all [frameEntry, frameSummary, memory, lease,
      List.map_map, Function.comp_def, apply_ite, Lifetimes.available]
    rename_i accepted
    constructor
    · exact ⟨accepted.1.1.1.2, accepted.2⟩
    · intro item _
      split_ifs <;> rfl
    all_goals assumption
  | leave id item =>
    simp only [frameEvent, transition, frameState, List.any_map, Function.comp_def,
      frameEntry, Prod.mk.injEq, summary_equal]
    simp [frameSummary, memory, lease, Function.comp_def, List.map_map, List.filter_map,
      Lifetimes.available]
    split <;> simp_all [frameEntry, frameSummary, memory, lease,
      List.map_map, Function.comp_def, apply_ite, Lifetimes.available]

theorem frame_step (timing : SysParams) (env : String → Nat) (delta : Nat)
    (state : State) (event : Event) :
    step timing env (frameState delta state) (frameEvent env delta event) =
      (step timing env state event).map (frameState delta) := by
  simp only [step, frame_transition]
  cases transition timing env state event with
  | none => rfl
  | some result =>
    simp [frameState, demand, memory, frameEntry, frameSummary, List.map_map, Function.comp_def]

/-- Reuse the opaque event proof for any uniform clock shift, with unchanged reserved peak. -/
theorem frame_run (timing : SysParams) (env : String → Nat) (delta : Nat)
    (events : List Event) (state : State) :
    run timing env (events.map (frameEvent env delta)) (frameState delta state) =
      (run timing env events state).map (frameState delta) := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
    simp only [List.map_cons, run, frame_step]
    cases step timing env state event with
    | none => rfl
    | some next => exact ih next

#verify_clean summary_injective
#verify_clean frame_transition
#verify_clean frame_run
end FormalRV.QParamSpecSys.ClockTranslation
