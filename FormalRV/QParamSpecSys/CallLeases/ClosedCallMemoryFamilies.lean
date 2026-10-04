import FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryIterations

/-! Compose closed opaque-memory families with changing identities, work and durations.
Each local block may contain overlapping calls and primitive operations. Saved local receipts
are reused with canonical global call IDs and retained caller readiness and historical peaks.
The global sort is derived from local sorts and separated block windows, without unrolling.
-/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryFamilies
open FormalRV.System.SysProg CallMemory ClosedCallMemoryEpoch
set_option autoImplicit false

def body (env : String → Nat) (boundary : Nat → Nat) (actions : Nat → List Action)
    (i : Nat) : List Action :=
  (actions i).map (CallMemoryClock.action env (boundary i))

theorem chunk_eq (env : String → Nat) (boundary : Nat → Nat)
    (actions : Nat → List Action) (i : Nat) :
    CallMemoryIterations.chunk (body env boundary actions) i =
      (unsorted (actions i)).map (fun original ↦
        CallMemoryIds.event (CallMemoryIterations.offset (body env boundary actions) i + ·)
          (ClockTranslation.frameEvent env (boundary i) original)) := by
  unfold CallMemoryIterations.chunk body
  rw [← Nat.add_zero (CallMemoryIterations.offset _ i), CallMemoryIds.indexed, Nat.add_zero]
  change (unsorted ((actions i).map (CallMemoryClock.action env (boundary i)))).map _ = _
  rw [CallMemoryClock.unsorted_shift, List.map_map]
  rfl

theorem piece_eq (env : String → Nat) (boundary : Nat → Nat)
    (actions : Nat → List Action) (i : Nat) :
    SortedCallMemoryIterations.piece env (body env boundary actions) i =
      ClosedCallMemoryEpoch.events env (CallMemoryIterations.offset (body env boundary actions) i)
        (boundary i) (actions i) := by
  unfold SortedCallMemoryIterations.piece CallMemoryIterations.chunk
  rw [CallMemoryIds.sorted_indexed]
  unfold body
  rw [CallMemoryClock.events_shift, List.map_map]
  rfl

theorem between (env : String → Nat) (boundary : Nat → Nat) (ordered : Monotone boundary)
    (actions : Nat → List Action)
    (deadline : ∀ i item, item ∈ unsorted (actions i) →
      item.time env ≤ boundary (i + 1) - boundary i)
    (i j : Nat) (earlier : i < j) (a b : Event)
    (first : a ∈ CallMemoryIterations.chunk (body env boundary actions) i)
    (second : b ∈ CallMemoryIterations.chunk (body env boundary actions) j) :
    CallMemoryIterations.before env a b := by
  rw [chunk_eq] at first second
  obtain ⟨a, present, rfl⟩ := List.mem_map.mp first
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp second
  have localOrder : boundary i ≤ boundary (i + 1) := ordered (Nat.le_succ i)
  have beforeNext := ordered (show i + 1 ≤ j by omega)
  have ends := deadline i a present
  simp only [CallMemoryIterations.before, CallMemoryIds.event_time,
    CallMemoryIds.event_rank, CallMemoryClock.event_time, CallMemoryClock.event_rank]
  by_cases zero : b.time env = 0
  · have rank := ClosedCallMemoryIterations.zero_rank env b zero
    have firstRank := ClosedMixedCallFamily.rank_le a
    rw [rank]
    omega
  · left
    omega

theorem iterations {timing : SysParams} {env : String → Nat} {inputs : List Lifetimes.Key}
    {bound : Nat} (boundary : Nat → Nat) (ordered : Monotone boundary)
    (actions : Nat → List Action)
    (saved : ∀ i, Certificate timing env (actions i) inputs)
    (returned : ∀ i, Boundary inputs (boundary (i + 1) - boundary i) bound (saved i).final)
    (before : State) (ready : Boundary inputs (boundary 0) bound before) (n : Nat) :
    ∃ after, run timing env
        ((List.range n).flatMap (SortedCallMemoryIterations.piece env (body env boundary actions)))
        before = some after ∧ Boundary inputs (boundary n) bound after := by
  induction n with
  | zero => exact ⟨before, rfl, ready⟩
  | succ n ih =>
      obtain ⟨middle, ran, ready⟩ := ih
      obtain ⟨after, localRun, finished⟩ := enter (saved n) (returned n)
        (CallMemoryIterations.offset (body env boundary actions) n) (boundary n) ready
      refine ⟨after, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, run_append, ran, Option.bind_some, piece_eq]
        exact localRun
      · simpa only [Nat.sub_add_cancel (ordered (Nat.le_succ n))] using finished

theorem certificate {timing : SysParams} {env : String → Nat} {inputs : List Lifetimes.Key}
    {bound : Nat} (boundary : Nat → Nat) (ordered : Monotone boundary) (zero : boundary 0 = 0)
    (actions : Nat → List Action)
    (saved : ∀ i, Certificate timing env (actions i) inputs)
    (returned : ∀ i, Boundary inputs (boundary (i + 1) - boundary i) bound (saved i).final)
    (deadline : ∀ i item, item ∈ unsorted (actions i) →
      item.time env ≤ boundary (i + 1) - boundary i) (n : Nat) :
    ∃ result : Certificate timing env
        (CallMemoryIterations.actions (body env boundary actions) n) inputs,
      Boundary inputs (boundary n) bound result.final := by
  have room : inputs.length ≤ bound :=
    (run_peak_mono (saved 0).executed).trans (returned 0).peak
  have start : Boundary inputs (boundary 0) bound (initial inputs) := by
    rw [zero]
    exact initial_boundary inputs bound room
  obtain ⟨after, ran, finished⟩ := iterations boundary ordered actions saved returned _ start n
  refine ⟨⟨after, ?_, (saved 0).uniqueInputs, finished.frames⟩, finished⟩
  rw [SortedCallMemoryIterations.canonical_events]
  · exact ran
  · intro i j earlier _ a first b second
    exact between env boundary ordered actions deadline i j earlier a b first second

#verify_clean chunk_eq
#verify_clean piece_eq
#verify_clean between
#verify_clean iterations
#verify_clean certificate
end FormalRV.QParamSpecSys.ClosedCallMemoryFamilies
