import FormalRV.QParamSpecSys.CallMemory.CallMemoryReadiness
import FormalRV.QParamSpecSys.Execution.LifetimeReadyReference

/-! Reuse a saved opaque-memory run on the caller's ready allocation and retained peaks.
Both the outside physical peak and the peak including private call reservations survive.
The rule changes neither ownership checks nor the full call windows.
-/
namespace FormalRV.QParamSpecSys.CallMemoryHistory
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false

def remembering (outsidePeak peak : Nat) (state : State) : State :=
  ⟨LifetimeFraming.remembering outsidePeak state.outside, state.frames, max peak state.peak⟩

theorem transition_remembering (timing : SysParams) (env : String → Nat)
    (outsidePeak peak : Nat) (state : State) (event : Event) :
    transition timing env (remembering outsidePeak peak state) event =
      (transition timing env state event).map
        (fun result ↦ (LifetimeFraming.remembering outsidePeak result.1, result.2)) := by
  have available (time : Nat) : Lifetimes.available
      (LifetimeFraming.remembering outsidePeak state.outside) time =
      Lifetimes.available state.outside time := rfl
  cases event with
  | primitive op =>
    have valid : Lifetimes.validStep timing env
        (LifetimeFraming.remembering outsidePeak state.outside) op =
        Lifetimes.validStep timing env state.outside op := rfl
    have localStep : Lifetimes.step timing env
        (LifetimeFraming.remembering outsidePeak state.outside) op =
        (Lifetimes.step timing env state.outside op).map
          (LifetimeFraming.remembering outsidePeak) := by
      simp only [Lifetimes.step, valid]
      split <;> simp [Lifetimes.advance, LifetimeFraming.remembering, max_assoc]
    simp only [transition, remembering, unprotected, localStep]
    split <;> cases Lifetimes.step timing env state.outside op <;> rfl
  | enter id summary =>
    simp only [transition, remembering]
    rw [available]
    simp only [LifetimeFraming.remembering, unprotected]
    split_ifs <;> first | contradiction | rfl
  | leave id summary =>
    simp only [transition, remembering]
    rw [available]
    simp only [LifetimeFraming.remembering]
    split_ifs <;> first | contradiction | simp only [Option.map_some, Option.map_none,
      max_assoc]

theorem step_remembering (timing : SysParams) (env : String → Nat)
    (outsidePeak peak : Nat) (state : State) (event : Event) :
    step timing env (remembering outsidePeak peak state) event =
      (step timing env state event).map (remembering outsidePeak peak) := by
  simp only [step, transition_remembering]
  cases transition timing env state event with
  | none => rfl
  | some result => simp [remembering, demand, LifetimeFraming.remembering, max_assoc]

theorem run_remembering (timing : SysParams) (env : String → Nat)
    (outsidePeak peak : Nat) (events : List Event) (state : State) :
    run timing env events (remembering outsidePeak peak state) =
      (run timing env events state).map (remembering outsidePeak peak) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih =>
    simp only [run, step_remembering]
    cases step timing env state event with
    | none => rfl
    | some next => simpa only [Option.map_some, Option.bind_some] using ih next

/-- The saved reference may already have a nonzero clock. The caller must own the same
ready keys and have no open frames; neither its readiness nor either history is reset. -/
theorem run_ready {entry : Nat} {timing : SysParams} {env : String → Nat}
    {events : List Event} {inputs : List Lifetimes.Key} {reference final actual : State}
    (accepted : run timing env events reference = some final)
    (later : ∀ event ∈ events, entry ≤ event.time env)
    (referenceFrames : reference.frames = [])
    (referenceKeys : reference.outside.live.map Lifetimes.Lease.key = inputs)
    (referenceReady : ∀ lease ∈ reference.outside.live, lease.busyUntil ≤ entry)
    (referenceClock : reference.outside.lastStart ≤ entry)
    (referenceSane : inputs.length ≤ reference.outside.peak)
    (frames : actual.frames = [])
    (keys : actual.outside.live.map Lifetimes.Lease.key = inputs)
    (ready : ∀ lease ∈ actual.outside.live, lease.busyUntil ≤ entry)
    (clock : actual.outside.lastStart ≤ entry)
    (outsideHistory : reference.outside.peak ≤ actual.outside.peak)
    (history : reference.peak ≤ actual.peak) :
    ∃ result, run timing env events actual = some result ∧
      CallMemoryReadiness.normalize entry result = CallMemoryReadiness.normalize entry
        (remembering actual.outside.peak actual.peak final) := by
  have actualNorm := LifetimeReadiness.normalize_initial entry actual.outside inputs keys ready
    clock (referenceSane.trans outsideHistory)
  have referenceNorm := LifetimeReadiness.normalize_initial entry
    (LifetimeFraming.remembering actual.outside.peak reference.outside) inputs
    referenceKeys referenceReady referenceClock (referenceSane.trans (Nat.le_max_right _ _))
  have peak : (LifetimeFraming.remembering actual.outside.peak reference.outside).peak =
      actual.outside.peak := max_eq_left outsideHistory
  rw [peak] at referenceNorm
  have same : CallMemoryReadiness.normalize entry actual = CallMemoryReadiness.normalize entry
      (remembering actual.outside.peak actual.peak reference) := by
    simp only [CallMemoryReadiness.normalize, remembering, frames, referenceFrames,
      max_eq_left history]
    exact congrArg (fun outside ↦ State.mk outside [] actual.peak)
      (actualNorm.trans referenceNorm.symm)
  apply CallMemoryReadiness.run_of_normalize (final :=
    remembering actual.outside.peak actual.peak final) ?_ later same
  rw [run_remembering, accepted]
  rfl

#verify_clean transition_remembering
#verify_clean step_remembering
#verify_clean run_remembering
#verify_clean run_ready

end FormalRV.QParamSpecSys.CallMemoryHistory
