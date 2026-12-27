import FormalRV.QParamSpecSys.CallMemory.CallMemoryIterations

/-!
# Closed opaque calls over an arbitrary caller allocation

This module handles closed opaque calls over an arbitrary caller allocation. A call may borrow any subset
of the retained inputs and reserve a different private block on each occurrence (`Scope`, `Closed`,
`locked`, `returned`). It proves the entry and return transitions (`roundtrip`, `returned_closed`) and,
for a family of calls, `certificate`, `peak_bound` and `returned_keys`; callee execution and service
contracts stay separate. Borrowed identities, readiness, historical peaks and all untouched leases are
retained.
-/
namespace FormalRV.QParamSpecSys.CallMemoryClosedFamily
open FormalRV.System.SysProg CallMemory Lifetimes
set_option autoImplicit false

structure Scope (inputs : List Key) (summary : Summary) : Prop where
  valid : summary.valid = true
  borrowed : summary.borrowed ⊆ inputs
  privateApart : ∀ key ∈ summary.privateKeys, key ∉ inputs
  outputs : summary.outputs = []

structure Closed (inputs : List Key) (time bound : Nat) (state : CallMemory.State) : Prop where
  frames : state.frames = []
  keys : state.outside.live.map Lease.key = inputs
  ready : ∀ lease ∈ state.outside.live, lease.busyUntil ≤ time
  clock : state.outside.lastStart ≤ time
  localPeak : state.outside.peak ≤ bound
  peak : state.peak ≤ bound

def locked (state : CallMemory.State) (summary : Summary) : List Lease :=
  state.outside.live.map fun lease ↦
    if summary.borrowed.contains lease.key then {lease with busyUntil := summary.finish} else lease

/-- The exact state at a closed return, including the caller's previous peak and untouched ports. -/
def returned (state : CallMemory.State) (summary : Summary) : CallMemory.State :=
  ⟨⟨locked state summary, max state.outside.peak state.outside.live.length, summary.finish⟩,
    [], max state.peak (state.outside.live.length + summary.privateSlots)⟩

theorem locked_keys (state : CallMemory.State) (summary : Summary) :
    (locked state summary).map Lease.key = state.outside.live.map Lease.key := by
  simp only [locked, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro lease _
  split <;> rfl

theorem locked_length (state : CallMemory.State) (summary : Summary) :
    (locked state summary).length = state.outside.live.length := by simp [locked]

theorem initial_closed (inputs : List Key) (bound : Nat) (room : inputs.length ≤ bound) :
    Closed inputs 0 bound (CallMemory.initial inputs) := by
  refine ⟨rfl, ?_, ?_, Nat.le_refl _, room, room⟩
  · simp [CallMemory.initial, Lifetimes.initial, Function.comp_def]
  · intro lease member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_refl _

theorem interval {inputs : List Key} {summary : Summary} (scope : Scope inputs summary) :
    summary.start ≤ summary.finish := by
  have valid := scope.valid
  simp only [Summary.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  tauto

theorem input_length {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    (closed : Closed inputs time bound state) : state.outside.live.length = inputs.length := by
  simpa only [List.length_map] using! congrArg List.length closed.keys

theorem borrowed_ready {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    {summary : Summary} (closed : Closed inputs time bound state) (scope : Scope inputs summary)
    (later : time ≤ summary.start) :
    summary.borrowed.all (available state.outside summary.start) = true := by
  apply List.all_eq_true.mpr
  intro key member
  obtain ⟨lease, live, equal⟩ := List.mem_map.mp (closed.keys.symm ▸ scope.borrowed member)
  apply List.any_eq_true.mpr
  exact ⟨lease, live, by simp [equal, (closed.ready lease live).trans later]⟩

theorem private_absent {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    {summary : Summary} (closed : Closed inputs time bound state) (scope : Scope inputs summary) :
    summary.privateKeys.all (fun key ↦ !state.outside.live.any (fun lease ↦ lease.key == key)) =
      true := by
  apply List.all_eq_true.mpr
  intro key member
  have absent : ∀ lease ∈ state.outside.live, lease.key ≠ key := by
    intro lease live equal
    apply scope.privateApart key member
    rw [← closed.keys]
    exact List.mem_map.mpr ⟨lease, live, equal⟩
  have none : state.outside.live.any (fun lease ↦ lease.key == key) = false := by
    apply List.any_eq_false.mpr
    intro lease live
    simpa only [beq_iff_eq] using! absent lease live
  rw [none]
  rfl

theorem locked_borrowed_ready {inputs : List Key} {summary : Summary}
    {time bound : Nat} {state : CallMemory.State}
    (closed : Closed inputs time bound state) (scope : Scope inputs summary) :
    summary.borrowed.all (available
      ⟨locked state summary, state.outside.peak, summary.start⟩ summary.finish) = true := by
  apply List.all_eq_true.mpr
  intro key member
  obtain ⟨lease, live, equal⟩ := List.mem_map.mp (closed.keys.symm ▸ scope.borrowed member)
  apply List.any_eq_true.mpr
  refine ⟨{lease with busyUntil := summary.finish}, ?_, by simp [equal]⟩
  exact List.mem_map.mpr ⟨lease, live, by simp [equal, member]⟩

/-- One canonical entry and return replaces a whole caller simulation. The scope premise
requires closed private returns and does not assume that the caller's memory checker succeeds. -/
theorem roundtrip {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    {summary : Summary} (timing : SysParams) (env : String → Nat) (id : Nat)
    (closed : Closed inputs time bound state) (scope : Scope inputs summary)
    (later : time ≤ summary.start) :
    CallMemory.run timing env [.enter id summary, .leave id summary] state =
      some (returned state summary) := by
  have ready := borrowed_ready closed scope later
  have absent := private_absent closed scope
  have returnReady := locked_borrowed_ready closed scope
  have order := interval scope
  have clock := closed.clock.trans later
  have space : state.outside.live.length ≤ state.outside.live.length + summary.privateSlots :=
    Nat.le_add_right _ _
  simp only [CallMemory.run, CallMemory.step, CallMemory.transition]
  simp only [closed.frames, scope.valid, clock, decide_true, List.any_nil, Bool.not_false,
    ready, absent, unprotected, List.all_nil, Bool.and_self, ↓reduceIte,
    List.nil_append, Option.bind_some]
  change ((some (⟨⟨locked state summary, state.outside.peak, summary.start⟩,
      [(id, summary)], max state.peak (demand
        ⟨⟨locked state summary, state.outside.peak, summary.start⟩, [(id, summary)], state.peak⟩)⟩ :
      CallMemory.State)).bind _) = _
  simp [Option.bind_some, returnReady, scope.outputs, order, returned, demand, locked_length,
    max_assoc, max_eq_left space]

theorem returned_closed {inputs : List Key} {time bound : Nat} {state : CallMemory.State}
    {summary : Summary} (closed : Closed inputs time bound state) (scope : Scope inputs summary)
    (later : time ≤ summary.start) (room : inputs.length + summary.privateSlots ≤ bound) :
    Closed inputs summary.finish bound (returned state summary) := by
  have width := input_length closed
  refine ⟨rfl, (locked_keys state summary).trans closed.keys, ?_, Nat.le_refl _,
    max_le closed.localPeak (by omega), max_le closed.peak (by simpa only [width] using! room)⟩
  intro lease member
  obtain ⟨before, live, rfl⟩ := List.mem_map.mp member
  split
  · exact Nat.le_refl _
  · exact (closed.ready before live).trans (later.trans (interval scope))

def body (summaries : Nat → Summary) (i : Nat) : List Action := [.call (summaries i)]

def boundary (inputs : List Key) (summaries : Nat → Summary) : Nat → CallMemory.State
  | 0 => CallMemory.initial inputs
  | i + 1 => returned (boundary inputs summaries i) (summaries i)

def readyAt (summaries : Nat → Summary) : Nat → Nat
  | 0 => 0
  | i + 1 => (summaries i).finish

theorem action_count (summaries : Nat → Summary) (n : Nat) :
    (CallMemoryIterations.actions (body summaries) n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [CallMemoryIterations.actions, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at *
      simpa [body] using! congrArg (· + 1) ih

theorem chunk_eq (summaries : Nat → Summary) (i : Nat) :
    CallMemoryIterations.chunk (body summaries) i =
      [.enter i (summaries i), .leave i (summaries i)] := by
  simp [CallMemoryIterations.chunk, CallMemoryIterations.offset, action_count,
    CallMemoryIterations.indexed, body, List.zipIdx_cons]

theorem starts_after (summaries : Nat → Summary)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start) (i : Nat) :
    readyAt summaries i ≤ (summaries i).start := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact separated i (i + 1) (Nat.lt_succ_self i)

theorem boundary_closed (inputs : List Key) (summaries : Nat → Summary) (bound : Nat)
    (initialRoom : inputs.length ≤ bound) (scopes : ∀ i, Scope inputs (summaries i))
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length + (summaries i).privateSlots ≤ bound) (n : Nat) :
    Closed inputs (readyAt summaries n) bound (boundary inputs summaries n) := by
  induction n with
  | zero => exact initial_closed inputs bound initialRoom
  | succ i ih => exact returned_closed ih (scopes i) (starts_after summaries separated i) (room i)

theorem local_order (env : String → Nat) (summaries : Nat → Summary) (i : Nat)
    (positive : (summaries i).start < (summaries i).finish) :
    (CallMemoryIterations.chunk (body summaries) i).Pairwise
      (CallMemoryIterations.before env) := by
  rw [chunk_eq]
  simp [CallMemoryIterations.before, Event.time, Event.rank, positive]

theorem between (env : String → Nat) (summaries : Nat → Summary) (i j : Nat)
    (first : (summaries i).start < (summaries i).finish)
    (second : (summaries j).start < (summaries j).finish)
    (separated : (summaries i).finish ≤ (summaries j).start)
    (a b : Event) (ha : a ∈ CallMemoryIterations.chunk (body summaries) i)
    (hb : b ∈ CallMemoryIterations.chunk (body summaries) j) :
    CallMemoryIterations.before env a b := by
  rw [chunk_eq] at ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [CallMemoryIterations.before, Event.time, Event.rank, first, second] <;> omega

/-- Arbitrary borrowed subsets, private-block sizes and ordered windows share one canonical
memory proof. No instruction body or whole-loop checker result is an input to this theorem. -/
def certificate (timing : SysParams) (env : String → Nat) (inputs : List Key)
    (summaries : Nat → Summary) (bound n : Nat)
    (unique : Lifetimes.unique inputs = true) (initialRoom : inputs.length ≤ bound)
    (scopes : ∀ i, Scope inputs (summaries i))
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length + (summaries i).privateSlots ≤ bound) :
    CallMemory.Certificate timing env (CallMemoryIterations.actions (body summaries) n) inputs :=
  CallMemoryIterations.certificate timing env (body summaries) (boundary inputs summaries) inputs n
    rfl unique (boundary_closed inputs summaries bound initialRoom scopes separated room n).frames
    (fun i _ ↦ local_order env summaries i (positive i))
    (fun i j hij _ a ha b hb ↦ between env summaries i j (positive i) (positive j)
      (separated i j hij) a b ha hb)
    (fun i _ ↦ by
      rw [chunk_eq]
      exact roundtrip timing env i
        (boundary_closed inputs summaries bound initialRoom scopes separated room i)
        (scopes i) (starts_after summaries separated i))

theorem peak_bound (timing : SysParams) (env : String → Nat) (inputs : List Key)
    (summaries : Nat → Summary) (bound n : Nat)
    (unique : Lifetimes.unique inputs = true) (initialRoom : inputs.length ≤ bound)
    (scopes : ∀ i, Scope inputs (summaries i))
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length + (summaries i).privateSlots ≤ bound) :
    (certificate timing env inputs summaries bound n unique initialRoom scopes positive separated
      room).final.peak ≤ bound :=
  (boundary_closed inputs summaries bound initialRoom scopes separated room n).peak

theorem returned_keys (timing : SysParams) (env : String → Nat) (inputs : List Key)
    (summaries : Nat → Summary) (bound n : Nat)
    (unique : Lifetimes.unique inputs = true) (initialRoom : inputs.length ≤ bound)
    (scopes : ∀ i, Scope inputs (summaries i))
    (positive : ∀ i, (summaries i).start < (summaries i).finish)
    (separated : ∀ i j, i < j → (summaries i).finish ≤ (summaries j).start)
    (room : ∀ i, inputs.length + (summaries i).privateSlots ≤ bound) :
    (certificate timing env inputs summaries bound n unique initialRoom scopes positive separated
      room).final.outside.live.map Lease.key = inputs :=
  (boundary_closed inputs summaries bound initialRoom scopes separated room n).keys

#verify_clean locked_keys
#verify_clean locked_length
#verify_clean initial_closed
#verify_clean interval
#verify_clean input_length
#verify_clean borrowed_ready
#verify_clean private_absent
#verify_clean locked_borrowed_ready
#verify_clean roundtrip
#verify_clean returned_closed
#verify_clean action_count
#verify_clean chunk_eq
#verify_clean starts_after
#verify_clean boundary_closed
#verify_clean local_order
#verify_clean between
#verify_clean certificate
#verify_clean peak_bound
#verify_clean returned_keys
end FormalRV.QParamSpecSys.CallMemoryClosedFamily
