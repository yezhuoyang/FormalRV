import FormalRV.QParamSpecSys.CallLeases.PrimitiveCallMemoryPorts

/-! Successful local memory rules supply event bounds for composition. A closed phase cannot
return a positive call at its entry clock: that call would have needed an earlier entry.
This fact proves stable rank ordering at shared phase boundaries without replaying traces. -/
namespace FormalRV.QParamSpecSys.CallMemoryTimeline
open FormalRV.System.SysProg Lifetimes CallMemory CallMemoryPortTransport PrimitiveCallMemoryPorts
set_option autoImplicit false

structure Since (entry : Nat) (state : CallMemory.State) : Prop where
  clock : entry ≤ state.outside.lastStart
  frames : ∀ frame ∈ state.frames, entry ≤ frame.2.start

theorem transition {timing : SysParams} {env : String → Nat} {entry : Nat}
    {before : CallMemory.State} {event : Event} {ledger : Ledger} {frames : List (Nat × Summary)}
    (incoming : Since entry before)
    (ran : CallMemory.transition timing env before event = some (ledger, frames)) :
    before.outside.lastStart ≤ event.time env ∧ ledger.lastStart = event.time env ∧
      (∀ frame ∈ frames, entry ≤ frame.2.start) ∧
      (entry < event.time env ∨ event.rank = 1) := by
  cases event with
  | primitive op =>
      simp only [CallMemory.transition] at ran
      split at ran
      · contradiction
      · obtain ⟨after, step, result⟩ := Option.bind_eq_some_iff.mp ran
        cases Option.some.inj result
        have valid := Lifetimes.step_valid step
        simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at valid
        exact ⟨valid.1.1.1.1.2, by rw [Lifetimes.step_eq_advance step]; rfl,
          incoming.frames, Or.inr rfl⟩
  | enter id summary =>
      simp only [CallMemory.transition] at ran
      split at ran
      · rename_i accepted
        have clock : before.outside.lastStart ≤ summary.start := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
          tauto
        cases Option.some.inj ran
        refine ⟨clock, rfl, ?_, Or.inr rfl⟩
        intro frame member
        rcases List.mem_append.mp member with old | fresh
        · exact incoming.frames frame old
        · rw [List.mem_singleton.mp fresh]
          exact incoming.clock.trans clock
      · contradiction
  | leave id summary =>
      simp only [CallMemory.transition] at ran
      split at ran
      · rename_i accepted
        have clock : before.outside.lastStart ≤ summary.finish := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
          tauto
        have opened : (id, summary) ∈ before.frames := by
          simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at accepted
          obtain ⟨frame, member, equal⟩ := accepted.1.1.1
          exact equal ▸ member
        have start := incoming.frames _ opened
        cases Option.some.inj ran
        refine ⟨clock, rfl, fun frame member ↦ incoming.frames frame (List.mem_filter.mp member).1, ?_⟩
        by_cases positive : summary.start < summary.finish
        · exact Or.inl (start.trans_lt positive)
        · exact Or.inr (if_neg positive)
      · contradiction

theorem step {timing : SysParams} {env : String → Nat} {entry : Nat}
    {before after : CallMemory.State} {event : Event} (incoming : Since entry before)
    (ran : CallMemory.step timing env before event = some after) :
    before.outside.lastStart ≤ event.time env ∧ after.outside.lastStart = event.time env ∧
      Since entry after ∧ (entry < event.time env ∨ event.rank = 1) := by
  obtain ⟨pair, moved, output⟩ := Option.bind_eq_some_iff.mp ran
  have facts := transition incoming moved
  cases Option.some.inj output
  exact ⟨facts.1, facts.2.1, ⟨facts.2.1.symm ▸ incoming.clock.trans facts.1,
    facts.2.2.1⟩, facts.2.2.2⟩

theorem run {timing : SysParams} {env : String → Nat} {entry : Nat}
    {before after : CallMemory.State} {events : List Event} (incoming : Since entry before)
    (ran : CallMemory.run timing env events before = some after) :
    before.outside.lastStart ≤ after.outside.lastStart ∧ Since entry after ∧
      ∀ event ∈ events, entry ≤ event.time env ∧ event.time env ≤ after.outside.lastStart ∧
        (entry < event.time env ∨ event.rank = 1) := by
  induction events generalizing before with
  | nil => cases Option.some.inj ran; exact ⟨Nat.le_refl _, incoming, by simp⟩
  | cons event rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      have head := step incoming first
      have result := ih head.2.2.1 tail
      have upper : event.time env ≤ after.outside.lastStart := head.2.1 ▸ result.1
      refine ⟨head.1.trans upper, result.2.1, ?_⟩
      intro item member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨incoming.clock.trans head.1, upper, head.2.2.2⟩
      · exact result.2.2 item inside

def initialAt (inputs : List Key) (entry : Nat) : CallMemory.State :=
  ⟨{Lifetimes.initial inputs with lastStart := entry}, [], inputs.length⟩

theorem initial_ready (inputs : List Key) (entry bound : Nat) (room : inputs.length ≤ bound) :
    Boundary inputs entry bound (initialAt inputs entry) ∧ Coherent (initialAt inputs entry) ∧
      Since entry (initialAt inputs entry) := by
  refine ⟨⟨⟨rfl, rfl, ?_, Nat.le_refl _, room, room⟩, ?_⟩, ?_, ⟨Nat.le_refl _, by simp [initialAt]⟩⟩
  · intro lease member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact Nat.zero_le _
  · simp [initialAt, Lifetimes.initial, List.map_map, Function.comp_def]
  · exact ⟨by simp [initialAt, Lifetimes.initial], Nat.le_refl _⟩

/-- A caller-side Hoare rule supplies its own timeline. Inhabitation is explicit through the
input-width premise; an impossible precondition cannot manufacture schedule bounds. -/
theorem of_rule {timing : SysParams} {env : String → Nat} {events : List Event}
    {inputs outputs : List Key} {entry finish bound : Nat}
    (room : inputs.length ≤ bound)
    (saved : ∀ before, Boundary inputs entry bound before → Coherent before →
      ∃ after, CallMemory.run timing env events before = some after ∧
        Boundary outputs finish bound after ∧ Coherent after) :
    ∀ event ∈ events, entry ≤ event.time env ∧ event.time env ≤ finish ∧
      (entry < event.time env ∨ event.rank = 1) := by
  have initial := initial_ready inputs entry bound room
  obtain ⟨after, ran, returned, _⟩ := saved _ initial.1 initial.2.1
  have facts := run initial.2.2 ran
  intro event member
  have item := facts.2.2 event member
  exact ⟨item.1, item.2.1.trans returned.closed.clock, item.2.2⟩

theorem rank_le_one (event : Event) : event.rank ≤ 1 := by
  cases event with
  | primitive | enter => exact Nat.le_refl _
  | leave => simp only [Event.rank]; split <;> decide

#verify_clean transition
#verify_clean step
#verify_clean run
#verify_clean initial_ready
#verify_clean of_rule
#verify_clean rank_le_one
end FormalRV.QParamSpecSys.CallMemoryTimeline
