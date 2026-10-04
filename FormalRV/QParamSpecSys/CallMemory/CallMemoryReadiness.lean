import FormalRV.QParamSpecSys.CallMemory.ClockFrames
import FormalRV.QParamSpecSys.Execution.LifetimeReadiness

/-! Transfer canonical opaque memory execution across readiness differences before entry.
Frames, borrowed footprints, private slots and history are retained exactly. Event times must
be at or after the normalization epoch; this rule cannot make an early use ready.
-/
namespace FormalRV.QParamSpecSys.CallMemoryReadiness

open FormalRV.System.SysProg CallMemory
set_option autoImplicit false
set_option maxHeartbeats 1600000

def normalize (entry : Nat) (state : State) : State :=
  ⟨LifetimeReadiness.normalize entry state.outside, state.frames, state.peak⟩

theorem transition_normalize (entry : Nat) (timing : SysParams) (env : String → Nat)
    (state : State) (event : Event) (later : entry ≤ event.time env) :
    transition timing env (normalize entry state) event =
      (transition timing env state event).map
        (fun result ↦ (LifetimeReadiness.normalize entry result.1, result.2)) := by
  have available (time : Nat) (after : entry ≤ time) :
      Lifetimes.available (LifetimeReadiness.normalize entry state.outside) time =
        Lifetimes.available state.outside time := by
    funext key
    exact LifetimeReadiness.available_normalize entry time state.outside key after
  cases event with
  | primitive op =>
      have localStep : Lifetimes.step timing env (LifetimeReadiness.normalize entry state.outside)
          op = (Lifetimes.step timing env state.outside op).map
            (LifetimeReadiness.normalize entry) := by
        simp only [Lifetimes.step, LifetimeReadiness.validStep_normalize entry timing env
          state.outside op later, LifetimeReadiness.advance_normalize entry timing env
          state.outside op later]
        split <;> rfl
      simp only [transition, normalize, unprotected, localStep]
      split <;> cases Lifetimes.step timing env state.outside op <;> rfl
  | enter id summary =>
      have start : entry ≤ summary.start := later
      have ready := available summary.start start
      simp only [transition, normalize]
      rw [ready]
      simp only [unprotected, LifetimeReadiness.normalize,
        List.any_map, Function.comp_def, max_le_iff, start, true_and]
      split
      · rename_i accepted
        have valid := accepted
        simp only [Bool.and_eq_true, Summary.valid, decide_eq_true_eq] at valid
        have order : summary.start ≤ summary.finish := by tauto
        have finish : entry ≤ summary.finish := start.trans order
        simp [List.map_map, Function.comp_def, apply_ite, max_eq_right start,
          max_eq_right finish]
      · rfl
  | leave id summary =>
      have finish : entry ≤ summary.finish := later
      have ready := available summary.finish finish
      simp only [transition, normalize]
      rw [ready]
      simp only [LifetimeReadiness.normalize,
        List.any_map, Function.comp_def, max_le_iff, finish, true_and]
      split
      · simp [List.map_map, Function.comp_def, List.map_append, max_eq_right finish]
      · rfl

theorem step_normalize (entry : Nat) (timing : SysParams) (env : String → Nat)
    (state : State) (event : Event) (later : entry ≤ event.time env) :
    step timing env (normalize entry state) event =
      (step timing env state event).map (normalize entry) := by
  simp only [step, transition_normalize entry timing env state event later]
  cases transition timing env state event with
  | none => rfl
  | some result => simp [normalize, demand, LifetimeReadiness.normalize]

theorem run_of_normalize {entry : Nat} {timing : SysParams} {env : String → Nat}
    {events : List Event} {reference final actual : State}
    (accepted : run timing env events reference = some final)
    (later : ∀ event ∈ events, entry ≤ event.time env)
    (same : normalize entry actual = normalize entry reference) :
    ∃ result, run timing env events actual = some result ∧
      normalize entry result = normalize entry final := by
  induction events generalizing reference actual with
  | nil =>
      cases Option.some.inj accepted
      exact ⟨actual, rfl, same⟩
  | cons event rest ih =>
      obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      have commutes := step_normalize entry timing env actual event (later event (by simp))
      rw [same, step_normalize entry timing env reference event (later event (by simp)), first]
        at commutes
      cases actualStep : step timing env actual event with
      | none => simp [actualStep] at commutes
      | some moved =>
          have normalized : normalize entry moved = normalize entry next := by
            simpa [actualStep] using commutes.symm
          obtain ⟨result, ran, equal⟩ := ih tail
            (fun event member ↦ later event (by simp [member])) normalized
          exact ⟨result, by simp only [run, actualStep, Option.bind_some, ran], equal⟩

#verify_clean transition_normalize
#verify_clean step_normalize
#verify_clean run_of_normalize

end FormalRV.QParamSpecSys.CallMemoryReadiness
