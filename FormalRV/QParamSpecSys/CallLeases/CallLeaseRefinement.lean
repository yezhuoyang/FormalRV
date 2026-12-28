import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-!
# Callee snapshots refined with real leases

This module refines the canonical callee snapshot with real leases, separating the caller's peak
history. `rebase` with `rebase_private`, `rebase_actual` and `rebase_finished` replaces the
reference ledger; `Certificate.run_ready_unordered` and `Certificate.ready_prefix_unordered` drop
the lease-order assumption; and `actual_snapshot_prefix` is the refinement result.
-/
namespace FormalRV.QParamSpecSys.CallLeaseRefinement
open FormalRV.System.SysProg Lifetimes CallMemoryRefinement CallLifetimeContract
set_option autoImplicit false

/-- Keep actual lease identities/readiness, but use the callee's proved local peak in its frame. -/
def rebase (reference : LocalSnapshot) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (reference.localState.live.map Lease.key))
    (privateEq : retained reference.summary.borrowed actual =
      retained reference.summary.borrowed reference.localState) : LocalSnapshot := by
  refine ⟨reference.id, reference.summary, {actual with peak := reference.localState.peak},
    ?_, reference.peakBound, reference.borrowedUnique, ?_, ?_⟩
  · change (retained reference.summary.borrowed actual).length ≤ reference.summary.privateSlots
    rw [privateEq]
    exact reference.privateBound
  · exact keys.nodup_iff.mpr reference.localUnique
  · intro key member
    exact keys.mem_iff.mpr (reference.borrowedPresent member)

theorem rebase_private (reference : LocalSnapshot) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (reference.localState.live.map Lease.key))
    (privateEq : retained reference.summary.borrowed actual =
      retained reference.summary.borrowed reference.localState) :
    CallMemoryReturn.privateLeases (rebase reference actual keys privateEq) =
      CallMemoryReturn.privateLeases reference := privateEq

theorem rebase_actual (reference : LocalSnapshot) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (reference.localState.live.map Lease.key))
    (privateEq : retained reference.summary.borrowed actual =
      retained reference.summary.borrowed reference.localState) :
    (rebase reference actual keys privateEq).localState.live = actual.live ∧
    (rebase reference actual keys privateEq).localState.peak = reference.localState.peak :=
  ⟨rfl, rfl⟩

theorem rebase_finished (reference : LocalSnapshot) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (reference.localState.live.map Lease.key))
    (privateEq : retained reference.summary.borrowed actual =
      retained reference.summary.borrowed reference.localState)
    (finished : CallMemoryReturn.Finished reference) :
    CallMemoryReturn.Finished (rebase reference actual keys privateEq) := by
  exact ⟨(rebase_private reference actual keys privateEq).trans finished.outputs, finished.ready⟩

#verify_clean rebase_private
#verify_clean rebase_actual
#verify_clean rebase_finished
end FormalRV.QParamSpecSys.CallLeaseRefinement


namespace FormalRV.QParamSpecSys.CallLifetimeContract
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem Certificate.run_ready_unordered {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate timing env fields name start finish ops) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (borrowed env (ordered env ops)))
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ start)
    (clock : actual.lastStart ≤ start) (sane : actual.live.length ≤ actual.peak) :
    ∃ result, run timing env (ordered env ops) actual = some result ∧
      result.peak = max actual.peak certificate.ledger.peak ∧
      (result.live.map Lease.key).Perm (certificate.ledger.live.map Lease.key) ∧
      retained (borrowed env (ordered env ops)) result =
        retained (borrowed env (ordered env ops)) certificate.ledger ∧
      result.peak ≤ max actual.peak certificate.budget.qubits := by
  obtain ⟨result, ran, _, peak, finalKeys, privateEq⟩ :=
    LifetimeLeaseRefinement.run_on_ready_permuted certificate.lifetime
      certificate.starts_after_entry keys ready clock sane
  refine ⟨result, ran, peak, finalKeys, privateEq, ?_⟩
  rw [peak]
  exact max_le_max_left _ certificate.peakBound

/-- Construct both reference and actual prefixes, preserving exact private output leases. -/
theorem Certificate.ready_prefix_unordered {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate timing env fields name start finish ops) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (borrowed env (ordered env ops)))
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ start)
    (clock : actual.lastStart ≤ start) (sane : actual.live.length ≤ actual.peak)
    {front rest : List SysOp} (partition : ordered env ops = front ++ rest) :
    ∃ reference result,
      run timing env front (initial (borrowed env (ordered env ops))) = some reference ∧
      run timing env front actual = some result ∧
      result.peak = max actual.peak reference.peak ∧ reference.peak ≤ certificate.budget.qubits ∧
      (result.live.map Lease.key).Perm (reference.live.map Lease.key) ∧
      retained (borrowed env (ordered env ops)) result =
        retained (borrowed env (ordered env ops)) reference := by
  have full : run timing env (front ++ rest) (initial (borrowed env (ordered env ops))) =
      some certificate.ledger := by
    rw [← partition]
    exact certificate.lifetime
  rw [run_append] at full
  obtain ⟨reference, ranFront, ranRest⟩ := Option.bind_eq_some_iff.mp full
  have later : ∀ op ∈ front, start ≤ op.startAt.toNs env := by
    intro op member
    apply certificate.starts_after_entry op
    rw [partition]
    exact List.mem_append_left rest member
  obtain ⟨result, ran, _, peak, finalKeys, privateEq⟩ :=
    LifetimeLeaseRefinement.run_on_ready_permuted ranFront later keys ready clock sane
  exact ⟨reference, result, ranFront, ran, peak,
    (run_peak_mono ranRest).trans certificate.peakBound, finalKeys, privateEq⟩

#verify_clean Certificate.run_ready_unordered
#verify_clean Certificate.ready_prefix_unordered
end FormalRV.QParamSpecSys.CallLifetimeContract

namespace FormalRV.QParamSpecSys.CallLeaseRefinement
open FormalRV.System.SysProg Lifetimes CallMemoryRefinement CallLifetimeContract SourceServices
set_option autoImplicit false

/-- Every actual local prefix yields the existing bounded frame, with its real physical leases. -/
theorem actual_snapshot_prefix {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak) (actual : Ledger)
    (keys : (actual.live.map Lease.key).Perm (localInputs env ops))
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ start)
    (clock : actual.lastStart ≤ start) (sane : actual.live.length ≤ actual.peak)
    {front rest : List SysOp} (partition : ordered env ops = front ++ rest) :
    ∃ (result : Ledger) (localState : LocalSnapshot), run timing env front actual = some result ∧
      localState.frame = (id, memorySummary storage memory) ∧
      localState.localState.live = result.live := by
  obtain ⟨reference, result, ranRef, ranActual, _, _, finalKeys, privateEq⟩ :=
    storage.ready_prefix_unordered actual keys ready clock sane partition
  let localRef := of_local_prefix id storage memory physicalBound partition ranRef
  let localActual := rebase localRef result finalKeys privateEq
  exact ⟨result, localActual, ranActual, rfl, rfl⟩

#verify_clean actual_snapshot_prefix
end FormalRV.QParamSpecSys.CallLeaseRefinement
