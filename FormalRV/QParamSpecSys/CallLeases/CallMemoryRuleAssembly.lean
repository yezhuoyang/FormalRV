import FormalRV.QParamSpecSys.CallLeases.CallMemoryTimeline
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryLoop

/-! Canonical composition from local caller rules. Their successful executions prove the
event bounds; the caller supplies only increasing phase boundaries and interface sizes.
Stable sorting and fresh call IDs are derived, without evaluating any phase or loop body. -/
namespace FormalRV.QParamSpecSys.CallMemoryRuleAssembly
open FormalRV.System.SysProg Lifetimes CallMemory CallMemoryPortTransport PrimitiveCallMemoryPorts
open CallMemoryIterations
set_option autoImplicit false

abbrev Rule (timing : SysParams) (env : String → Nat) (events : List Event)
    (inputs outputs : List Key) (entry finish bound : Nat) :=
  ∀ before, Boundary inputs entry bound before → Coherent before →
    ∃ after, CallMemory.run timing env events before = some after ∧
      Boundary outputs finish bound after ∧ Coherent after

theorem rebase {timing : SysParams} {env : String → Nat} {events : List Event}
    {inputs outputs : List Key} {entry finish bound : Nat} (base : Nat)
    (saved : Rule timing env events inputs outputs entry finish bound) :
    Rule timing env (events.map (CallMemoryIds.event (base+·))) inputs outputs entry finish bound := by
  intro before incoming healthy
  obtain ⟨after, ran, ready, final⟩ := saved before incoming healthy
  have renamed := CallMemoryIds.run timing env (base+·)
    (fun _ _ same ↦ Nat.add_left_cancel same) events before
  rw [ClosedCallMemoryLoop.state_id base incoming.closed.frames, ran, Option.map_some,
    ClosedCallMemoryLoop.state_id base ready.closed.frames] at renamed
  exact ⟨after, renamed, ready, final⟩

theorem indexed_bounds {timing : SysParams} {env : String → Nat} {actions : List Action}
    {inputs outputs : List Key} {entry finish bound : Nat} (base : Nat)
    (room : inputs.length ≤ bound)
    (saved : Rule timing env (events env actions) inputs outputs entry finish bound)
    (event : Event) (member : event ∈ indexed base actions) :
    entry ≤ event.time env ∧ event.time env ≤ finish ∧
      (entry < event.time env ∨ event.rank = 1) := by
  have sorted : event ∈ StableSort.byTimeRank (Event.time env) Event.rank (indexed base actions) := by
    rw [StableSort.byTimeRank_eq]
    exact (List.mem_insertionSort _).mpr member
  rw [CallMemoryIds.sorted_indexed] at sorted
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp sorted
  simpa only [CallMemoryIds.event_time, CallMemoryIds.event_rank] using
    CallMemoryTimeline.of_rule room saved original present

theorem canonical_events {timing : SysParams} {env : String → Nat}
    (body : Nat → List Action) (ports : Nat → List Key) (time : Nat → Nat) (bound n : Nat)
    (ordered : Monotone time) (room : ∀ i, i < n → (ports i).length ≤ bound)
    (localRun : ∀ i, i < n → Rule timing env (events env (body i))
      (ports i) (ports (i+1)) (time i) (time (i+1)) bound) :
    events env (actions body n) =
      (List.range n).flatMap (SortedCallMemoryIterations.piece env body) := by
  have between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, CallMemoryIterations.before env a b := by
    intro i j earlier inside a first b second
    have hi : i < n := earlier.trans inside
    have left := indexed_bounds (offset body i) (room i hi) (localRun i hi) a first
    have right := indexed_bounds (offset body j) (room j inside) (localRun j inside) b second
    have separation := ordered (Nat.succ_le_of_lt earlier)
    change time (i+1) ≤ time j at separation
    have ranks := CallMemoryTimeline.rank_le_one a
    unfold CallMemoryIterations.before
    omega
  exact SortedCallMemoryIterations.canonical_events env body n between

theorem iterations {timing : SysParams} {env : String → Nat}
    (body : Nat → List Action) (ports : Nat → List Key) (time : Nat → Nat) (bound n : Nat)
    (ordered : Monotone time) (room : ∀ i, i < n → (ports i).length ≤ bound)
    (localRun : ∀ i, i < n → Rule timing env (events env (body i))
      (ports i) (ports (i+1)) (time i) (time (i+1)) bound) :
    Rule timing env (events env (actions body n)) (ports 0) (ports n) (time 0) (time n) bound := by
  rw [canonical_events body ports time bound n ordered room localRun]
  have iterate := CallMemoryRules.iterate (SortedCallMemoryIterations.piece env body)
    (fun i state ↦ Boundary (ports i) (time i) bound state ∧ Coherent state) n (by
      intro i legal before incoming
      have same := CallMemoryIds.sorted_indexed env (offset body i) (body i)
      change ∃ after, CallMemory.run timing env
        (StableSort.byTimeRank (Event.time env) Event.rank (indexed (offset body i) (body i))) before =
        some after ∧ _
      rw [same]
      exact rebase (offset body i) (localRun i legal) before incoming.1 incoming.2)
  intro before incoming healthy
  exact iterate before ⟨incoming, healthy⟩

#verify_clean rebase
#verify_clean indexed_bounds
#verify_clean canonical_events
#verify_clean iterations
end FormalRV.QParamSpecSys.CallMemoryRuleAssembly
