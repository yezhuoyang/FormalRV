import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly
import FormalRV.QParamSpecSys.CallMemory.CallMemoryPeakRules

/-! Carry a local quantitative peak witness through canonical mixed-loop assembly. Event sorting
and call-ID rebasing reuse the ordinary boundary rules; the caller proves one local witness.
Neither gadget instructions nor a list of intermediate heap states is expanded. -/
namespace FormalRV.QParamSpecSys.CallMemoryPeakAssembly
open FormalRV.System.SysProg Lifetimes CallMemory CallMemoryPortTransport PrimitiveCallMemoryPorts
open CallMemoryIterations CallMemoryRuleAssembly
set_option autoImplicit false

theorem rebase_run {timing : SysParams} {env : String → Nat} {events : List Event}
    {before after : CallMemory.State} (base : Nat)
    (entry : before.frames = []) (finish : after.frames = [])
    (ran : CallMemory.run timing env events before = some after) :
    CallMemory.run timing env (events.map (CallMemoryIds.event (base+·))) before = some after := by
  have renamed := CallMemoryIds.run timing env (base+·)
    (fun _ _ same ↦ Nat.add_left_cancel same) events before
  rw [ClosedCallMemoryLoop.state_id base entry, ran, Option.map_some,
    ClosedCallMemoryLoop.state_id base finish] at renamed
  exact renamed

theorem iterations_peak {timing : SysParams} {env : String → Nat}
    (body : Nat → List Action) (ports : Nat → List Key) (time : Nat → Nat) (bound n hit floor : Nat)
    (ordered : Monotone time) (room : ∀ i, i < n → (ports i).length ≤ bound)
    (localRun : ∀ i, i < n → Rule timing env (events env (body i))
      (ports i) (ports (i+1)) (time i) (time (i+1)) bound)
    (inside : hit < n)
    (witness : ∀ before after, Boundary (ports hit) (time hit) bound before →
      Coherent before → CallMemory.run timing env (events env (body hit)) before = some after →
      floor ≤ after.peak) :
    CallMemoryRules.Triple timing env (events env (actions body n))
      (fun state ↦ Boundary (ports 0) (time 0) bound state ∧ Coherent state)
      (fun state ↦ (Boundary (ports n) (time n) bound state ∧ Coherent state) ∧
        floor ≤ state.peak) := by
  rw [CallMemoryRuleAssembly.canonical_events body ports time bound n ordered room localRun]
  apply CallMemoryPeakRules.loop_peak (SortedCallMemoryIterations.piece env body)
    (fun i state ↦ Boundary (ports i) (time i) bound state ∧ Coherent state) n hit floor inside
  · intro i legal before incoming
    unfold SortedCallMemoryIterations.piece CallMemoryIterations.chunk
    rw [CallMemoryIds.sorted_indexed]
    exact rebase (offset body i) (localRun i legal) before incoming.1 incoming.2
  · intro before after incoming ran
    obtain ⟨reference, original, ready, _⟩ := localRun hit inside before incoming.1 incoming.2
    have shifted := rebase_run (offset body hit) incoming.1.closed.frames ready.closed.frames original
    unfold SortedCallMemoryIterations.piece CallMemoryIterations.chunk at ran
    rw [CallMemoryIds.sorted_indexed] at ran
    have same := Option.some.inj (ran.symm.trans shifted)
    rw [same]
    exact witness before reference incoming.1 incoming.2 original

#verify_clean rebase_run
#verify_clean iterations_peak
end FormalRV.QParamSpecSys.CallMemoryPeakAssembly
