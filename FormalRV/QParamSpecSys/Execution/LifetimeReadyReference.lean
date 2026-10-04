import FormalRV.QParamSpecSys.Execution.LifetimeReadiness

/-! Reuse a saved lifetime run whose input leases already have a nonzero entry clock.
Caller and reference must own the same keys and be ready at entry. Historical peaks remain
in the canonical ledger, and return readiness follows from the saved final leases. -/
namespace FormalRV.QParamSpecSys.LifetimeReadyReference
open FormalRV.System.SysProg Lifetimes LifetimeReadiness LifetimeFraming
set_option autoImplicit false

theorem normalized_ready {entry finish : Nat} {actual reference : Ledger}
    (same : normalize entry actual = normalize entry reference) (interval : entry ≤ finish)
    (ready : ∀ lease ∈ reference.live, lease.busyUntil ≤ finish) :
    ∀ lease ∈ actual.live, lease.busyUntil ≤ finish := by
  intro lease member
  have present : {lease with busyUntil := max entry lease.busyUntil} ∈
      (normalize entry reference).live := by
    rw [← same]
    exact List.mem_map.mpr ⟨lease, member, rfl⟩
  obtain ⟨other, inside, equal⟩ := List.mem_map.mp present
  have busy := congrArg Lease.busyUntil equal
  have bound := ready other inside
  change max entry other.busyUntil = max entry lease.busyUntil at busy
  omega

theorem normalized_clock {entry finish : Nat} {actual reference : Ledger}
    (same : normalize entry actual = normalize entry reference) (interval : entry ≤ finish)
    (clock : reference.lastStart ≤ finish) : actual.lastStart ≤ finish := by
  have equal := congrArg Ledger.lastStart same
  change max entry actual.lastStart = max entry reference.lastStart at equal
  omega

/-- Transfer a local run from an already shifted ready ledger, without executing the body again. -/
theorem run_ready {entry : Nat} {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {inputs : List Key} {reference final actual : Ledger}
    (accepted : run timing env ops reference = some final)
    (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env)
    (referenceKeys : reference.live.map Lease.key = inputs)
    (referenceReady : ∀ lease ∈ reference.live, lease.busyUntil ≤ entry)
    (referenceClock : reference.lastStart ≤ entry)
    (referenceSane : inputs.length ≤ reference.peak)
    (keys : actual.live.map Lease.key = inputs)
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ entry)
    (clock : actual.lastStart ≤ entry) (history : reference.peak ≤ actual.peak) :
    ∃ result, run timing env ops actual = some result ∧
      normalize entry result = normalize entry (remembering actual.peak final) ∧
      result.peak = max actual.peak final.peak ∧
      result.live.map Lease.key = final.live.map Lease.key := by
  have refNorm := normalize_initial entry (remembering actual.peak reference) inputs
    referenceKeys referenceReady referenceClock
    (referenceSane.trans (Nat.le_max_right _ _))
  have refPeak : (remembering actual.peak reference).peak = actual.peak := max_eq_left history
  rw [refPeak] at refNorm
  have actualNorm := normalize_initial entry actual inputs keys ready clock
    (referenceSane.trans history)
  obtain ⟨result, ran, same⟩ := run_of_normalize (run_remembering accepted actual.peak)
    later (actualNorm.trans refNorm.symm)
  have finalKeys := normalized_keys same
  exact ⟨result, ran, same, normalized_peak same, finalKeys⟩

#verify_clean normalized_ready
#verify_clean normalized_clock
#verify_clean run_ready
end FormalRV.QParamSpecSys.LifetimeReadyReference
