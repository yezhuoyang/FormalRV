import FormalRV.QParamSpecSys.CallExecution.CallBoundaryCoherence

/-!
# Readiness premises from accepted call entry

This module proves `enter_prefixes`: an accepted entry supplies every readiness, ordering and local space
premise needed to reuse the callee's certificate.
-/
namespace FormalRV.QParamSpecSys.CallEntryExecution
open FormalRV.System.SysProg Lifetimes CallMemoryReturn CallMemoryRefinement
open CallMemorySeparation CallBorrowedView CallBoundaryCoherence CallLifetimeContract
set_option autoImplicit false

/-- Reuse the callee proof at actual entry, including every prefix and exact private outputs. -/
theorem enter_prefixes {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {id : Nat}
    {summary : CallMemory.Summary} {fields : List (String × Nat)} {name : String}
    {start finish : Nat} {ops : List SysOp}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (inputsEq : summary.borrowed = borrowed env (ordered env ops))
    (startEq : summary.start = start)
    (snapshot : ReadySnapshot before physical) (coherent : Coherent snapshot)
    (separated : Separated before) (locked : CallBorrowedLocks.Locked before)
    (accepted : CallMemory.step timing env before (.enter id summary) = some after)
    (clock : physical.lastStart ≤ summary.start) :
    ∃ callee : LocalSnapshot, ∃ result : ReadySnapshot after physical,
      callee.frame = (id, summary) ∧ result.locals = snapshot.locals ++ [callee] ∧
      result.outside = snapshot.outside ∧ Coherent result ∧
      Separated after ∧ CallBorrowedLocks.Locked after ∧
      callee.localState.live.length = callee.localState.peak ∧
      callee.localState.peak = summary.borrowed.length ∧
      (∀ front rest, ordered env ops = front ++ rest →
        ∃ reference actual,
          run timing env front (initial summary.borrowed) = some reference ∧
          run timing env front callee.localState = some actual ∧
          actual.peak = max callee.localState.peak reference.peak ∧
          reference.peak ≤ storage.budget.qubits ∧
          (actual.live.map Lease.key).Perm (reference.live.map Lease.key) ∧
          retained summary.borrowed actual = retained summary.borrowed reference) := by
  obtain ⟨callee, frame, _, localClock, agreement, _, empty, ready, peak, size, keys⟩ :=
    entry_view_exact snapshot separated accepted
  have idEq := congrArg Prod.fst frame
  have summaryEq := congrArg Prod.snd frame
  change callee.id = id at idEq
  change callee.summary = summary at summaryEq
  have localAccepted :
      CallMemory.step timing env before (.enter callee.id callee.summary) = some after := by
    rw [idEq, summaryEq]
    exact accepted
  let result := CallEntryReadiness.enter snapshot callee empty separated.outsideUnique localAccepted
  refine ⟨callee, result, frame, rfl, rfl,
    enter_coherent snapshot coherent callee empty agreement separated.outsideUnique localAccepted,
    step_separated separated accepted, CallBorrowedLocks.step_locked locked accepted,
    size.trans peak.symm, peak, ?_⟩
  intro front rest partition
  have sane : callee.localState.live.length ≤ callee.localState.peak := by omega
  have readyAt : ∀ lease ∈ callee.localState.live, lease.busyUntil ≤ start := startEq ▸ ready
  have clockAt : callee.localState.lastStart ≤ start := by
    rw [localClock, ← startEq]
    exact clock
  simpa only [← inputsEq] using! storage.ready_prefix_unordered callee.localState
    (inputsEq ▸ keys) readyAt clockAt sane partition

#verify_clean enter_prefixes
end FormalRV.QParamSpecSys.CallEntryExecution
