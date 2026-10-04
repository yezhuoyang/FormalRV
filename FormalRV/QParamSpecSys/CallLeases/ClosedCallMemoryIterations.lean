import FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryEpoch
import FormalRV.QParamSpecSys.CallMemory.SortedCallMemoryIterations
import FormalRV.QParamSpecSys.CallMemory.ClosedMixedCallFamily

/-! Repeat a saved closed mixed opaque-memory block without evaluating its event interpreter.
Canonical global IDs and stable ordering are derived from the source action lists. Only the
local return boundary and the local event deadline are required, for every natural trip count.
-/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryIterations
open FormalRV.System.SysProg CallMemory ClosedCallMemoryEpoch
set_option autoImplicit false

def body (env : String → Nat) (period : Nat) (actions : List Action) (i : Nat) : List Action :=
  actions.map (CallMemoryClock.action env (i * period))

theorem chunk_eq (env : String → Nat) (period : Nat) (actions : List Action) (i : Nat) :
    CallMemoryIterations.chunk (body env period actions) i =
      (unsorted actions).map (fun original ↦
        CallMemoryIds.event (CallMemoryIterations.offset (body env period actions) i + ·)
          (ClockTranslation.frameEvent env (i * period) original)) := by
  unfold CallMemoryIterations.chunk body
  rw [← Nat.add_zero (CallMemoryIterations.offset _ i), CallMemoryIds.indexed, Nat.add_zero]
  change (unsorted (actions.map (CallMemoryClock.action env (i * period)))).map _ = _
  rw [CallMemoryClock.unsorted_shift, List.map_map]
  rfl

theorem piece_eq (env : String → Nat) (period : Nat) (actions : List Action) (i : Nat) :
    SortedCallMemoryIterations.piece env (body env period actions) i =
      ClosedCallMemoryEpoch.events env (CallMemoryIterations.offset (body env period actions) i)
        (i * period) actions := by
  unfold SortedCallMemoryIterations.piece CallMemoryIterations.chunk
  rw [CallMemoryIds.sorted_indexed]
  unfold body
  rw [CallMemoryClock.events_shift, List.map_map]
  rfl

theorem zero_rank (env : String → Nat) (item : Event) (zero : item.time env = 0) :
    item.rank = 1 := by
  cases item with
  | primitive op => rfl
  | enter id summary => rfl
  | leave id summary => simp only [Event.time] at zero; simp [Event.rank, zero]

theorem between (env : String → Nat) (period : Nat) (actions : List Action)
    (deadline : ∀ item ∈ unsorted actions, item.time env ≤ period)
    (i j : Nat) (earlier : i < j) (a b : Event)
    (first : a ∈ CallMemoryIterations.chunk (body env period actions) i)
    (second : b ∈ CallMemoryIterations.chunk (body env period actions) j) :
    CallMemoryIterations.before env a b := by
  rw [chunk_eq] at first second
  obtain ⟨a, present, rfl⟩ := List.mem_map.mp first
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp second
  have order : period + i * period ≤ j * period := by
    simpa only [Nat.succ_mul, Nat.add_comm] using
      Nat.mul_le_mul_right period (Nat.succ_le_of_lt earlier)
  have ends := deadline a present
  simp only [CallMemoryIterations.before, CallMemoryIds.event_time,
    CallMemoryIds.event_rank, CallMemoryClock.event_time, CallMemoryClock.event_rank]
  by_cases zero : b.time env = 0
  · have rank := zero_rank env b zero
    have firstRank := ClosedMixedCallFamily.rank_le a
    rw [rank]
    omega
  · left
    omega

theorem iterations {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} {period bound : Nat}
    (saved : Certificate timing env actions inputs)
    (returned : Boundary inputs period bound saved.final) (n : Nat) :
    ∃ after, run timing env
        ((List.range n).flatMap (SortedCallMemoryIterations.piece env (body env period actions)))
        (initial inputs) = some after ∧ Boundary inputs (n * period) bound after := by
  have room : inputs.length ≤ bound := (run_peak_mono saved.executed).trans returned.peak
  induction n with
  | zero => exact ⟨initial inputs, rfl,
      by simpa only [Nat.zero_mul] using initial_boundary inputs bound room⟩
  | succ n ih =>
    obtain ⟨before, ran, ready⟩ := ih
    obtain ⟨after, localRun, finished⟩ := enter saved returned
      (CallMemoryIterations.offset (body env period actions) n) (n * period) ready
    refine ⟨after, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, run_append, ran, Option.bind_some, piece_eq]
      exact localRun
    · simpa only [Nat.succ_mul, Nat.add_comm] using finished

theorem certificate {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs : List Lifetimes.Key} {period bound : Nat}
    (saved : Certificate timing env actions inputs)
    (returned : Boundary inputs period bound saved.final)
    (deadline : ∀ item ∈ unsorted actions, item.time env ≤ period) (n : Nat) :
    ∃ result : Certificate timing env
        (CallMemoryIterations.actions (body env period actions) n) inputs,
      Boundary inputs (n * period) bound result.final := by
  obtain ⟨after, ran, finished⟩ := iterations saved returned n
  refine ⟨⟨after, ?_, saved.uniqueInputs, finished.frames⟩, finished⟩
  rw [SortedCallMemoryIterations.canonical_events]
  · exact ran
  · intro i j earlier _ a first b second
    exact between env period actions deadline i j earlier a b first second

#verify_clean chunk_eq
#verify_clean piece_eq
#verify_clean between
#verify_clean iterations
#verify_clean certificate

end FormalRV.QParamSpecSys.ClosedCallMemoryIterations
