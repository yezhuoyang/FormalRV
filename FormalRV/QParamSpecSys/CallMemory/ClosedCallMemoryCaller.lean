import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily

/-! Run a family of closed calls from the actual caller state. The proof constructs each
successor using the canonical entry/return rule and retains both historical peaks. It does
not assume an initialized caller ledger or a successful whole-loop checker. -/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryCaller
open FormalRV.System.SysProg CallMemory CallMemoryClosedFamily
set_option autoImplicit false

def readyAt (entry : Nat) (summaries : Nat → Summary) : Nat → Nat
  | 0 => entry
  | i+1 => (summaries i).finish

theorem readyAt_succ (entry : Nat) (summaries : Nat → Summary) (i : Nat) :
    readyAt entry summaries (i+1) = (summaries i).finish := rfl

theorem starts_after (entry : Nat) (summaries : Nat → Summary)
    (first : entry ≤ (summaries 0).start)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start) (i : Nat) :
    readyAt entry summaries i ≤ (summaries i).start := by
  cases i with
  | zero => exact first
  | succ i => exact separated i (i+1) (Nat.lt_succ_self i)

theorem chunks {inputs : List Lifetimes.Key} {entry bound : Nat} {before : State}
    (timing : SysParams) (env : String → Nat) (summaries : Nat → Summary)
    (incoming : Closed inputs entry bound before)
    (scopes : ∀ i, Scope inputs (summaries i)) (first : entry ≤ (summaries 0).start)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length+(summaries i).privateSlots ≤ bound) (n : Nat) :
    ∃ after, run timing env ((List.range n).flatMap (CallMemoryIterations.chunk (body summaries)))
      before = some after ∧ Closed inputs (readyAt entry summaries n) bound after := by
  induction n with
  | zero => exact ⟨before, rfl, incoming⟩
  | succ n ih =>
      obtain ⟨middle, ran, closed⟩ := ih
      have later := starts_after entry summaries first separated n
      refine ⟨returned middle (summaries n), ?_,
        returned_closed closed (scopes n) later (room n)⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, run_append, ran, Option.bind_some, chunk_eq]
      exact roundtrip timing env n closed (scopes n) later

/-- Canonical sorting and global call identifiers are derived, not supplied as assumptions. -/
theorem run_from_caller {inputs : List Lifetimes.Key} {entry bound : Nat} {before : State}
    (timing : SysParams) (env : String → Nat) (summaries : Nat → Summary)
    (incoming : Closed inputs entry bound before)
    (scopes : ∀ i, Scope inputs (summaries i)) (first : entry ≤ (summaries 0).start)
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length+(summaries i).privateSlots ≤ bound) (n : Nat) :
    ∃ after, run timing env (events env (CallMemoryIterations.actions (body summaries) n))
      before = some after ∧ Closed inputs (readyAt entry summaries n) bound after := by
  rw [CallMemoryIterations.canonical_events env (body summaries) n
    (fun i _ ↦ local_order env summaries i (positive i))
    (fun i j less _ a ha b hb ↦ between env summaries i j (positive i) (positive j)
      (separated i j less) a b ha hb)]
  exact chunks timing env summaries incoming scopes first separated room n

#verify_clean readyAt_succ
#verify_clean starts_after
#verify_clean chunks
#verify_clean run_from_caller
end FormalRV.QParamSpecSys.ClosedCallMemoryCaller
