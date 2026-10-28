import FormalRV.QParamSpecSys.CallExecution.LifetimeSelection

/-!
# Order-independent results of local lifetime selections

This module proves `finish`: a local result is an ownership and readiness boundary, independent of the
order in which its leases are stored. Retargeting requires the same complete leases, exact peak and exact
clock.
-/
namespace FormalRV.QParamSpecSys.LifetimeSelectionResult
open FormalRV.System.SysProg Lifetimes LifetimeSelection LifetimeLeaseRefinement
set_option autoImplicit false

theorem finish {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before reference after : Ledger} (checked : Derivation timing env ops before reference)
    (same : Equivalent reference after) : Derivation timing env ops before after := by
  intro actual incoming
  obtain ⟨result, ran, related⟩ := checked actual incoming
  exact ⟨result, ran, related.live.trans same.live, related.peak.trans same.peak,
    related.clock.trans same.clock⟩

#verify_clean finish
end FormalRV.QParamSpecSys.LifetimeSelectionResult
