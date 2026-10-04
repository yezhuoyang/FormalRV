import FormalRV.QParamSpecSys.CallMemory.CallMemoryReadiness
import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract

/-! Translate an entire canonical caller-memory certificate, including stable event ordering,
zero-duration entry/return ranks and canonical zero-ready initial inputs. No memory checker is
rerun. The resulting ledger preserves the exact peak and returned identities.
-/
namespace FormalRV.QParamSpecSys.CallMemoryClock

open FormalRV.System.SysProg CallMemory
set_option autoImplicit false
set_option maxHeartbeats 1600000

def action (env : String → Nat) (delta : Nat) : Action → Action
  | .primitive op => .primitive (ClockTranslation.operation env delta op)
  | .call summary => .call (ClockTranslation.frameSummary delta summary)

theorem event_time (env : String → Nat) (delta : Nat) (event : Event) :
    (ClockTranslation.frameEvent env delta event).time env = event.time env + delta := by
  cases event <;> rfl

theorem event_rank (env : String → Nat) (delta : Nat) (event : Event) :
    (ClockTranslation.frameEvent env delta event).rank = event.rank := by
  cases event <;> simp [ClockTranslation.frameEvent, Event.rank, ClockTranslation.frameSummary]

theorem unsorted_shift (env : String → Nat) (delta : Nat) (actions : List Action) :
    unsorted (actions.map (action env delta)) =
      (unsorted actions).map (ClockTranslation.frameEvent env delta) := by
  have indexed (items : List Action) (first : Nat) :
      (((items.map (action env delta)).zipIdx first).flatMap (fun (item, id) ↦
        match item with
        | .primitive op => [.primitive op]
        | .call summary => [.enter id summary, .leave id summary])) =
      (((items.zipIdx first).flatMap (fun (item, id) ↦ match item with
        | .primitive op => [.primitive op]
        | .call summary => [.enter id summary, .leave id summary])).map
          (ClockTranslation.frameEvent env delta)) := by
    induction items generalizing first with
    | nil => rfl
    | cons item rest ih =>
        cases item <;> simp [action, List.zipIdx_cons, ClockTranslation.frameEvent, ih]
  exact indexed actions 0

theorem events_shift (env : String → Nat) (delta : Nat) (actions : List Action) :
    events env (actions.map (action env delta)) =
      (events env actions).map (ClockTranslation.frameEvent env delta) := by
  rw [events, events, unsorted_shift, StableSort.byTimeRank_eq, StableSort.byTimeRank_eq]
  symm
  apply List.map_insertionSort
  intro a _ b _
  simp only [event_time, event_rank, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

theorem run_translated {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} (saved : Certificate timing env actions inputs) (delta : Nat) :
    ∃ actual, run timing env (events env (actions.map (action env delta))) (initial inputs) =
      some actual ∧
      CallMemoryReadiness.normalize delta actual =
        CallMemoryReadiness.normalize delta (ClockTranslation.frameState delta saved.final) := by
  have reference : run timing env
      ((events env actions).map (ClockTranslation.frameEvent env delta))
      (ClockTranslation.frameState delta (initial inputs)) =
        some (ClockTranslation.frameState delta saved.final) := by
    rw [ClockTranslation.frame_run, saved.executed]
    rfl
  have same : CallMemoryReadiness.normalize delta (initial inputs) =
      CallMemoryReadiness.normalize delta (ClockTranslation.frameState delta (initial inputs)) := by
    simp only [CallMemoryReadiness.normalize, ClockTranslation.frameState, initial, List.map_nil]
    congr 1
    exact ClockLifetimeContract.initial_normalization delta inputs
  rw [events_shift]
  apply CallMemoryReadiness.run_of_normalize reference ?_ same
  intro moved member
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  rw [event_time]
  exact Nat.le_add_left _ _

noncomputable def certificate {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} (saved : Certificate timing env actions inputs) (delta : Nat) :
    Certificate timing env (actions.map (action env delta)) inputs where
  final := Classical.choose (run_translated saved delta)
  executed := (Classical.choose_spec (run_translated saved delta)).1
  uniqueInputs := saved.uniqueInputs
  closed := by
    have equal := congrArg State.frames (Classical.choose_spec (run_translated saved delta)).2
    simpa only [CallMemoryReadiness.normalize, ClockTranslation.frameState, saved.closed,
      List.map_nil] using equal

theorem peak {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} (saved : Certificate timing env actions inputs) (delta : Nat) :
    (certificate saved delta).final.peak = saved.final.peak := by
  have equal := congrArg State.peak (Classical.choose_spec (run_translated saved delta)).2
  simpa only [certificate, CallMemoryReadiness.normalize, ClockTranslation.frameState] using equal

theorem returned_keys {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} (saved : Certificate timing env actions inputs) (delta : Nat) :
    (certificate saved delta).final.outside.live.map Lifetimes.Lease.key =
      saved.final.outside.live.map Lifetimes.Lease.key := by
  have equal := congrArg (fun state ↦ state.outside.live.map Lifetimes.Lease.key)
    (Classical.choose_spec (run_translated saved delta)).2
  simpa only [certificate, CallMemoryReadiness.normalize, LifetimeReadiness.normalize,
    ClockTranslation.frameState, ClockTranslation.memory, ClockTranslation.lease,
    List.map_map, Function.comp_def] using equal

#verify_clean event_rank
#verify_clean unsorted_shift
#verify_clean events_shift
#verify_clean certificate
#verify_clean peak
#verify_clean returned_keys

end FormalRV.QParamSpecSys.CallMemoryClock
