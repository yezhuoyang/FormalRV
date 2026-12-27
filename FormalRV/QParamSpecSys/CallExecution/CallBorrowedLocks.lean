import FormalRV.QParamSpecSys.CallExecution.CallBorrowedView

/-!
# Borrowed leases stay locked in the opaque-call ledger

This module proves that active borrowed leases remain locked to return in the canonical opaque-call
ledger. `Locked` states the invariant; `initial_locked`, `untouched_lease`, `step_locked`, `run_locked`
and `prefix_locked` show that it holds initially and is preserved by every step, run and prefix.
-/
namespace FormalRV.QParamSpecSys.CallBorrowedLocks
open FormalRV.System.SysProg Lifetimes CallMemory CallMemorySeparation
set_option autoImplicit false

def Locked (state : CallMemory.State) : Prop :=
  ∀ frame ∈ state.frames, ∀ key ∈ frame.2.borrowed,
    ∃ lease ∈ state.outside.live, lease.key = key ∧ lease.busyUntil = frame.2.finish

theorem initial_locked (inputs : List Key) : Locked (CallMemory.initial inputs) := by
  simp [Locked, CallMemory.initial]

theorem untouched_lease {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} {lease : Lease}
    (accepted : Lifetimes.step timing env before op = some after) (member : lease ∈ before.live)
    (untouched : lease.key ∉ LifetimeFrame.touched env op) : lease ∈ after.live := by
  have notReleased : lease.key ∉ releasedKeys env op :=
    fun member ↦ untouched (List.mem_append_right _ member)
  have notUsed : lease.key ∉ usedKeys env op :=
    fun member ↦ untouched (List.mem_append_left _ (List.mem_append_right _ member))
  rw [Lifetimes.step_eq_advance accepted]
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨lease, List.mem_filter.mpr ⟨member, by simp [notReleased]⟩,
    by simp [notUsed]⟩

theorem step_locked {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {event : Event}
    (incoming : Locked before)
    (accepted : CallMemory.step timing env before event = some after) : Locked after := by
  cases event with
  | primitive op =>
    obtain ⟨untouched, ran, frames⟩ := primitive_unprotected accepted
    intro frame member key borrowed
    rw [frames] at member
    obtain ⟨lease, live, equal, locked⟩ := incoming frame member key borrowed
    refine ⟨lease, ?_, equal, locked⟩
    apply untouched_lease ran live
    intro touched
    exact unprotected_disjoint untouched frame member touched
      (equal.symm ▸ List.mem_append_left _ borrowed)
  | enter id summary =>
    have shape := CallEntryReadiness.entry_shape accepted
    have untouched := (enter_conditions accepted).2.1
    intro frame member key borrowed
    rw [shape.2.1] at member
    rcases List.mem_append.mp member with old | added
    · obtain ⟨lease, live, equal, locked⟩ := incoming frame old key borrowed
      have notBorrowed : lease.key ∉ summary.borrowed := by
        intro member
        exact unprotected_disjoint untouched frame old (List.mem_append_left _ member)
          (equal.symm ▸ List.mem_append_left _ borrowed)
      refine ⟨lease, ?_, equal, locked⟩
      rw [shape.1]
      exact List.mem_map.mpr ⟨lease, live, by simp [notBorrowed]⟩
    · have equalFrame : frame = (id, summary) := by simpa using! added
      subst frame
      obtain ⟨lease, live, ready⟩ := List.any_eq_true.mp
        (CallEntryReadiness.entry_borrowed_ready accepted key borrowed)
      have equal : lease.key = key := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ready
        exact ready.1
      refine ⟨{lease with busyUntil := summary.finish}, ?_, equal, rfl⟩
      rw [shape.1]
      exact List.mem_map.mpr ⟨lease, live, by simp [equal, borrowed]⟩
  | leave id summary =>
    have shape := CallMemoryReturn.leave_shape accepted
    intro frame member key borrowed
    rw [shape.2.1] at member
    obtain ⟨lease, live, equal, locked⟩ := incoming frame (List.mem_filter.mp member).1 key borrowed
    refine ⟨lease, ?_, equal, locked⟩
    rw [shape.1]
    exact List.mem_append_left _ live

theorem run_locked {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {events : List Event}
    (incoming : Locked before)
    (accepted : CallMemory.run timing env events before = some after) : Locked after := by
  induction events generalizing before with
  | nil => cases Option.some.inj accepted; exact incoming
  | cons event rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
    exact ih (step_locked incoming first) tail

theorem prefix_locked {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Key}
    (certificate : CallMemory.Certificate timing env actions inputs)
    {front rest : List Event} (partition : events env actions = front ++ rest) :
    ∃ middle, CallMemory.run timing env front (CallMemory.initial inputs) = some middle ∧
      Locked middle ∧ Separated middle ∧ demand middle ≤ certificate.final.peak := by
  obtain ⟨middle, ran, separated, bound⟩ := prefix_separated certificate partition
  exact ⟨middle, ran, run_locked (initial_locked inputs) ran, separated, bound⟩

#verify_clean initial_locked
#verify_clean untouched_lease
#verify_clean step_locked
#verify_clean run_locked
#verify_clean prefix_locked
end FormalRV.QParamSpecSys.CallBorrowedLocks
