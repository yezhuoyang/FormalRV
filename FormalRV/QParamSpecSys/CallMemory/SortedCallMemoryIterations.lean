import FormalRV.QParamSpecSys.CallMemory.CallMemoryIterations
import FormalRV.QParamSpecSys.Core.StableSortBlocks

/-! Canonical repetition of mixed opaque-memory blocks whose internal events may interleave.
Each block is sorted locally; only separation between blocks is required. Global call numbering
is retained, including return-before-entry ranks at a shared boundary.
-/
namespace FormalRV.QParamSpecSys.SortedCallMemoryIterations
open FormalRV.System.SysProg CallMemory CallMemoryIterations
set_option autoImplicit false

def piece (env : String → Nat) (body : Nat → List Action) (i : Nat) : List Event :=
  StableSort.byTimeRank (Event.time env) Event.rank (chunk body i)

theorem canonical_events (env : String → Nat) (body : Nat → List Action) (n : Nat)
    (between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, before env a b) :
    events env (actions body n) = (List.range n).flatMap (piece env body) := by
  change StableSort.byTimeRank _ _ (indexed 0 (actions body n)) = _
  rw [indexed_iterations]
  unfold piece
  simp only [StableSort.byTimeRank_eq]
  change ((List.range n).flatMap (chunk body)).insertionSort (before env) =
    (List.range n).flatMap (fun i ↦ (chunk body i).insertionSort (before env))
  apply StableSortBlocks.sort_flatMap
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ordered
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range]
  exact between i j ordered hj

def certificate (timing : SysParams) (env : String → Nat)
    (body : Nat → List Action) (boundary : Nat → State) (inputs : List Lifetimes.Key) (n : Nat)
    (initialState : boundary 0 = initial inputs) (unique : Lifetimes.unique inputs = true)
    (closed : (boundary n).frames = [])
    (between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, before env a b)
    (localRun : ∀ i, i < n → run timing env (piece env body i) (boundary i) =
      some (boundary (i + 1))) : Certificate timing env (actions body n) inputs where
  final := boundary n
  executed := by
    rw [canonical_events env body n between, ← initialState]
    exact run_chunks timing env (piece env body) boundary n localRun
  uniqueInputs := unique
  closed := closed

#verify_clean canonical_events
#verify_clean certificate

end FormalRV.QParamSpecSys.SortedCallMemoryIterations
