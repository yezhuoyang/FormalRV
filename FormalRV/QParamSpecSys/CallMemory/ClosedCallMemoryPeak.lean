import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryCaller

/-! A nonempty family of closed calls reserves the last call's workspace on top of the retained
caller allocation. This is a fact about the actual canonical reservation execution, including
historical peaks, rather than a claimed lower bound for all physical reschedulings. -/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryPeak
open FormalRV.System.SysProg CallMemory CallMemoryClosedFamily
set_option autoImplicit false

theorem chunks_peak {inputs : List Lifetimes.Key} {entry bound : Nat} {before after : State}
    (timing : SysParams) (env : String → Nat) (summaries : Nat → Summary)
    (incoming : Closed inputs entry bound before)
    (scopes : ∀ i, Scope inputs (summaries i)) (first : entry ≤ (summaries 0).start)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length+(summaries i).privateSlots ≤ bound) (n : Nat)
    (ran : run timing env ((List.range (n+1)).flatMap
      (CallMemoryIterations.chunk (body summaries))) before = some after) :
    inputs.length+(summaries n).privateSlots ≤ after.peak := by
  obtain ⟨middle, prefixRun, ready⟩ := ClosedCallMemoryCaller.chunks timing env summaries
    incoming scopes first separated room n
  have last := roundtrip timing env n ready (scopes n)
    (ClosedCallMemoryCaller.starts_after entry summaries first separated n)
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, run_append, prefixRun, Option.bind_some, chunk_eq, last] at ran
  have same := Option.some.inj ran
  rw [← same]
  change inputs.length+(summaries n).privateSlots ≤
    max middle.peak (middle.outside.live.length+(summaries n).privateSlots)
  rw [input_length ready]
  exact le_max_right _ _

theorem run_peak {inputs : List Lifetimes.Key} {entry bound : Nat} {before after : State}
    (timing : SysParams) (env : String → Nat) (summaries : Nat → Summary)
    (incoming : Closed inputs entry bound before)
    (scopes : ∀ i, Scope inputs (summaries i)) (first : entry ≤ (summaries 0).start)
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length+(summaries i).privateSlots ≤ bound) (n : Nat)
    (ran : run timing env (events env
      (CallMemoryIterations.actions (body summaries) (n+1))) before = some after) :
    inputs.length+(summaries n).privateSlots ≤ after.peak := by
  rw [CallMemoryIterations.canonical_events env (body summaries) (n+1)
    (fun i _ ↦ local_order env summaries i (positive i))
    (fun i j less _ a ha b hb ↦ between env summaries i j (positive i) (positive j)
      (separated i j less) a b ha hb)] at ran
  exact chunks_peak timing env summaries incoming scopes first separated room n ran

#verify_clean chunks_peak
#verify_clean run_peak
end FormalRV.QParamSpecSys.ClosedCallMemoryPeak
