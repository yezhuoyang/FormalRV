import FormalRV.QParamSpecSys.CallMemory.CallMemory

/-!
# Composition of variable-length opaque-memory traces

This module composes variable-length opaque-memory traces using the canonical global call numbering and
the stable event order (`indexed`, `actions`, `offset`, `chunk`, `before`). An iteration supplies its own
transition proof, and the parent never re-executes that iteration (`chunks_ordered`, `canonical_events`,
`run_chunks`, `run_iterations`, `certificate`). Empty loops and equal-time return and entry boundaries
are included.
-/
namespace FormalRV.QParamSpecSys.CallMemoryIterations
open FormalRV.System.SysProg CallMemory
set_option autoImplicit false

def indexed (base : Nat) (actions : List Action) : List Event :=
  (actions.zipIdx base).flatMap fun (action, id) ↦ match action with
    | .primitive op => [.primitive op]
    | .call summary => [.enter id summary, .leave id summary]

def actions (body : Nat → List Action) (n : Nat) : List Action := (List.range n).flatMap body
def offset (body : Nat → List Action) (i : Nat) : Nat := (actions body i).length
def chunk (body : Nat → List Action) (i : Nat) : List Event := indexed (offset body i) (body i)

theorem indexed_append (base : Nat) (left right : List Action) :
    indexed base (left ++ right) = indexed base left ++ indexed (base + left.length) right := by
  simp [indexed, List.zipIdx_append, List.flatMap_append]

theorem indexed_iterations (body : Nat → List Action) (n : Nat) :
    indexed 0 (actions body n) = (List.range n).flatMap (chunk body) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [actions, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, indexed_append, Nat.zero_add]
      simpa only [actions, chunk, offset] using! congrArg (· ++ chunk body n) ih

def before (env : String → Nat) (a b : Event) : Prop :=
  a.time env < b.time env ∨ a.time env = b.time env ∧ a.rank ≤ b.rank

instance (env : String → Nat) : DecidableRel (before env) := fun _ _ ↦ inferInstanceAs
  (Decidable (_ < _ ∨ _ = _ ∧ _ ≤ _))

theorem sorted_identity (env : String → Nat) (items : List Event)
    (ordered : items.Pairwise (before env)) :
    StableSort.byTimeRank (Event.time env) Event.rank items = items := by
  rw [StableSort.byTimeRank_eq]
  change items.insertionSort (before env) = items
  induction items with
  | nil => rfl
  | cons item rest ih =>
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
      rw [List.insertionSort_cons_of_forall_rel (before env) first, ih tail]

theorem chunks_ordered (env : String → Nat) (body : Nat → List Action) (n : Nat)
    (localOrder : ∀ i, i < n → (chunk body i).Pairwise (before env))
    (between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, before env a b) :
    ((List.range n).flatMap (chunk body)).Pairwise (before env) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.pairwise_append]
      refine ⟨ih (fun i hi ↦ localOrder i (Nat.lt_succ_of_lt hi))
        (fun i j hij hj ↦ between i j hij (Nat.lt_succ_of_lt hj)),
        localOrder n (Nat.lt_succ_self n), ?_⟩
      intro a ha b hb
      obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
      exact between i n (List.mem_range.mp hi) (Nat.lt_succ_self n) a hai b hb

theorem canonical_events (env : String → Nat) (body : Nat → List Action) (n : Nat)
    (localOrder : ∀ i, i < n → (chunk body i).Pairwise (before env))
    (between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, before env a b) :
    events env (actions body n) = (List.range n).flatMap (chunk body) := by
  change StableSort.byTimeRank (Event.time env) Event.rank (indexed 0 (actions body n)) = _
  rw [indexed_iterations]
  exact sorted_identity env _ (chunks_ordered env body n localOrder between)

theorem run_chunks (timing : SysParams) (env : String → Nat)
    (pieces : Nat → List Event) (boundary : Nat → State) (n : Nat)
    (localRun : ∀ i, i < n → run timing env (pieces i) (boundary i) =
      some (boundary (i + 1))) :
    run timing env ((List.range n).flatMap pieces) (boundary 0) = some (boundary n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, run_append, ih (fun i hi ↦ localRun i (Nat.lt_succ_of_lt hi))]
      exact localRun n (Nat.lt_succ_self n)

theorem run_iterations (timing : SysParams) (env : String → Nat)
    (body : Nat → List Action) (boundary : Nat → State) (n : Nat)
    (localRun : ∀ i, i < n → run timing env (chunk body i) (boundary i) =
      some (boundary (i + 1))) :
    run timing env ((List.range n).flatMap (chunk body)) (boundary 0) = some (boundary n) :=
  run_chunks timing env (chunk body) boundary n localRun

def certificate (timing : SysParams) (env : String → Nat)
    (body : Nat → List Action) (boundary : Nat → State) (inputs : List Lifetimes.Key) (n : Nat)
    (initialState : boundary 0 = initial inputs) (unique : Lifetimes.unique inputs = true)
    (closed : (boundary n).frames = [])
    (localOrder : ∀ i, i < n → (chunk body i).Pairwise (before env))
    (between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, before env a b)
    (localRun : ∀ i, i < n → run timing env (chunk body i) (boundary i) =
      some (boundary (i + 1))) : Certificate timing env (actions body n) inputs where
  final := boundary n
  executed := by
    rw [canonical_events env body n localOrder between, ← initialState]
    exact run_iterations timing env body boundary n localRun
  uniqueInputs := unique
  closed := closed

#verify_clean indexed_append
#verify_clean indexed_iterations
#verify_clean canonical_events
#verify_clean run_chunks
#verify_clean run_iterations
#verify_clean certificate
end FormalRV.QParamSpecSys.CallMemoryIterations
