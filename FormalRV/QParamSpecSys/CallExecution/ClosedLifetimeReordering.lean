import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionReturn

/-! Reuse a complete primitive lifetime proof when a gadget's inferred borrowed-input list
has a different order. The candidate endpoints must be exact lease permutations, including
readiness, clock and peak. Private operations preserve the input identities. No execution is
replayed and no capacity or timing condition is weakened. -/
namespace FormalRV.QParamSpecSys.ClosedLifetimeReordering
open FormalRV.System.SysProg Lifetimes LifetimeLeaseRefinement
set_option autoImplicit false

theorem run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {reference final before after : Ledger} {inputs : List Key}
    (executed : Lifetimes.run timing env ops reference = some final)
    (entry : Equivalent before reference) (exit : Equivalent after final)
    (privateOps : ∀ op ∈ ops, LifetimeInputOrder.privateOnly env inputs op)
    (initialKeys : before.live.map Lease.key = inputs)
    (finalKeys : after.live.map Lease.key = inputs) (unique : inputs.Nodup) :
    Lifetimes.run timing env ops before = some after := by
  obtain ⟨result, actual, related⟩ := LifetimeInputOrder.run_permuted executed entry
  have livePermutation : result.live.Perm after.live := related.live.trans exit.live.symm
  have returned : (result.live.map Lease.key).Perm inputs := by
    rw [← finalKeys]
    exact livePermutation.map Lease.key
  have order := LifetimeInputOrder.returned_order actual privateOps initialKeys returned
  have live := LifetimeSelectionReturn.ordered_eq livePermutation
    (order.trans finalKeys.symm) (finalKeys ▸ unique)
  have equal : result = after := by
    cases result
    cases after
    simp only [Ledger.mk.injEq]
    exact ⟨live, related.peak.trans exit.peak.symm, related.clock.trans exit.clock.symm⟩
  rwa [equal] at actual

#verify_clean run
end FormalRV.QParamSpecSys.ClosedLifetimeReordering
