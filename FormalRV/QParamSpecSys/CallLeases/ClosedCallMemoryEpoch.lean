import FormalRV.QParamSpecSys.CallMemory.CallMemoryHistory
import FormalRV.QParamSpecSys.CallMemory.CallMemoryIds
import FormalRV.QParamSpecSys.CallLeases.CallMemoryClock
import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily

/-! A closed mixed caller block reuses its saved opaque-memory proof at any later epoch and
fresh call-ID base. Actual input readiness and both historical peaks are carried to its return.
Physical/protocol execution, SSA and source/service contracts remain distinct obligations.
-/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryEpoch
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false

structure Boundary (inputs : List Lifetimes.Key) (time bound : Nat) (state : State) : Prop
    extends CallMemoryClosedFamily.Closed inputs time bound state where
  outsideSane : inputs.length ≤ state.outside.peak
  sane : inputs.length ≤ state.peak

theorem initial_boundary (inputs : List Lifetimes.Key) (bound : Nat)
    (room : inputs.length ≤ bound) : Boundary inputs 0 bound (initial inputs) :=
  ⟨CallMemoryClosedFamily.initial_closed inputs bound room, Nat.le_refl _, Nat.le_refl _⟩

def events (env : String → Nat) (base epoch : Nat) (actions : List Action) : List Event :=
  (CallMemory.events env actions).map (fun item ↦
    CallMemoryIds.event (base + ·) (ClockTranslation.frameEvent env epoch item))

theorem enter {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} {period bound : Nat}
    (saved : Certificate timing env actions inputs)
    (returned : Boundary inputs period bound saved.final)
    (base epoch : Nat) {before : State} (ready : Boundary inputs epoch bound before) :
    ∃ after, run timing env (events env base epoch actions) before = some after ∧
      Boundary inputs (period + epoch) bound after := by
  have shifted : run timing env
      ((CallMemory.events env actions).map (ClockTranslation.frameEvent env epoch))
      (ClockTranslation.frameState epoch (initial inputs)) =
      some (ClockTranslation.frameState epoch saved.final) := by
    rw [ClockTranslation.frame_run, saved.executed]
    rfl
  have renamed := CallMemoryIds.run timing env (base + ·) (fun _ _ h ↦ Nat.add_left_cancel h)
    ((CallMemory.events env actions).map (ClockTranslation.frameEvent env epoch))
    (ClockTranslation.frameState epoch (initial inputs))
  rw [shifted] at renamed
  have reference : run timing env (events env base epoch actions)
      (ClockTranslation.frameState epoch (initial inputs)) =
      some (ClockTranslation.frameState epoch saved.final) := by
    simpa only [events, List.map_map, Function.comp_def, CallMemoryIds.state,
      ClockTranslation.frameState, initial, saved.closed, List.map_nil, Option.map_some]
      using renamed
  obtain ⟨after, ran, same⟩ := CallMemoryHistory.run_ready reference
    (inputs := inputs) (actual := before) (entry := epoch)
    (by intro item member
        obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
        simp only [CallMemoryIds.event_time, CallMemoryClock.event_time]
        exact Nat.le_add_left _ _)
    rfl
    (by simp [ClockTranslation.frameState, ClockTranslation.memory, ClockTranslation.lease,
      initial, Lifetimes.initial, List.map_map, Function.comp_def])
    (by intro lease member
        simp only [ClockTranslation.frameState, ClockTranslation.memory, initial,
          Lifetimes.initial, List.map_map, Function.comp_def] at member
        obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
        simp [ClockTranslation.lease])
    (by simp [ClockTranslation.frameState, ClockTranslation.memory, initial, Lifetimes.initial])
    (Nat.le_refl _) ready.frames ready.keys ready.ready ready.clock ready.outsideSane ready.sane
  have outside := congrArg State.outside same
  have frames := congrArg State.frames same
  have peak := congrArg State.peak same
  have outsidePeak := LifetimeReadiness.normalized_peak outside
  have keys := LifetimeReadiness.normalized_keys outside
  have finalFrames : after.frames = [] := by
    simpa only [CallMemoryReadiness.normalize, CallMemoryHistory.remembering,
      ClockTranslation.frameState, saved.closed, List.map_nil] using frames
  have finalPeak : after.peak = max before.peak saved.final.peak := peak
  have finalOutsidePeak : after.outside.peak =
      max before.outside.peak saved.final.outside.peak := outsidePeak
  refine ⟨after, ran, ⟨⟨finalFrames, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact keys.trans ((ClockLifetimeContract.memory_keys epoch saved.final.outside).trans
      returned.keys)
  · apply LifetimeReadyReference.normalized_ready outside (Nat.le_add_left _ _)
    intro lease member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact Nat.add_le_add_right (returned.ready original present) epoch
  · apply LifetimeReadyReference.normalized_clock outside (Nat.le_add_left _ _)
    exact Nat.add_le_add_right returned.clock epoch
  · rw [finalOutsidePeak]
    exact max_le ready.localPeak returned.localPeak
  · rw [finalPeak]
    exact max_le ready.peak returned.peak
  · rw [finalOutsidePeak]
    exact ready.outsideSane.trans (Nat.le_max_left _ _)
  · rw [finalPeak]
    exact ready.sane.trans (Nat.le_max_left _ _)

#verify_clean initial_boundary
#verify_clean enter

end FormalRV.QParamSpecSys.ClosedCallMemoryEpoch
