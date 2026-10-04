import FormalRV.QParamSpecSys.CallMemory.CallMemoryRules
import FormalRV.QParamSpecSys.CallMemory.CallMemoryIds
import FormalRV.QParamSpecSys.CallMemory.SortedCallMemoryIterations

/-! Compose local closed-memory rules into canonical mixed loops. Call IDs are rebased
automatically and each child may have its own locally sorted call/primitive events. The
invariant carries actual leases, readiness and peaks; no list of evaluated states is needed. -/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryLoop
open FormalRV.System.SysProg CallMemory CallMemoryIterations CallMemoryClosedFamily CallMemoryRules
set_option autoImplicit false

theorem state_id (base : Nat) {state : State} (closed : state.frames = []) :
    CallMemoryIds.state (base+·) state = state := by
  cases state
  simp_all [CallMemoryIds.state]

theorem rebase {timing : SysParams} {env : String → Nat} {events : List Event}
    {inputs outputs : List Lifetimes.Key} {entry finish bound : Nat} (base : Nat)
    (saved : Triple timing env events (Closed inputs entry bound) (Closed outputs finish bound)) :
    Triple timing env (events.map (CallMemoryIds.event (base+·)))
      (Closed inputs entry bound) (Closed outputs finish bound) := by
  intro before ready
  obtain ⟨after, ran, final⟩ := saved before ready
  have renamed := CallMemoryIds.run timing env (base+·)
    (fun _ _ same ↦ Nat.add_left_cancel same) events before
  rw [state_id base ready.frames, ran, Option.map_some, state_id base final.frames] at renamed
  exact ⟨after, renamed, final⟩

theorem iterations {timing : SysParams} {env : String → Nat} (body : Nat → List Action)
    (ports : Nat → List Lifetimes.Key) (time : Nat → Nat) (bound n : Nat)
    (between : ∀ i j, i < j → j < n → ∀ a ∈ chunk body i,
      ∀ b ∈ chunk body j, before env a b)
    (localRun : ∀ i, i < n → Triple timing env (events env (body i))
      (Closed (ports i) (time i) bound) (Closed (ports (i+1)) (time (i+1)) bound)) :
    Triple timing env (events env (actions body n))
      (Closed (ports 0) (time 0) bound) (Closed (ports n) (time n) bound) := by
  rw [SortedCallMemoryIterations.canonical_events env body n between]
  apply iterate (SortedCallMemoryIterations.piece env body)
    (fun i ↦ Closed (ports i) (time i) bound) n
  intro i legal
  have same := CallMemoryIds.sorted_indexed env (offset body i) (body i)
  change Triple timing env
    (StableSort.byTimeRank (Event.time env) Event.rank (indexed (offset body i) (body i)))
    (Closed (ports i) (time i) bound) (Closed (ports (i+1)) (time (i+1)) bound)
  exact same.symm ▸ rebase (offset body i) (localRun i legal)

#verify_clean state_id
#verify_clean rebase
#verify_clean iterations
end FormalRV.QParamSpecSys.ClosedCallMemoryLoop
