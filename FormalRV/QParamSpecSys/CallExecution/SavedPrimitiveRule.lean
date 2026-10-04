import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly

/-! Lift a once-checked primitive phase to actual ready caller ports. The callee's
implementation is not replayed; caller allocation order and peak history are retained. -/
namespace FormalRV.QParamSpecSys.SavedPrimitiveRule
open FormalRV.System.SysProg Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false

theorem of_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs outputs : List Key} {final : Ledger} {entry finish bound : Nat}
    (saved : Lifetimes.run timing env ops (initial inputs) = some final)
    (ports : (final.live.map Lease.key).Perm outputs)
    (ready : ∀ lease ∈ final.live, lease.busyUntil ≤ finish)
    (clock : final.lastStart ≤ finish) (peak : final.peak ≤ bound)
    (elapsed : entry ≤ finish) (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env) :
    Rule timing env (CallMemory.events env (ops.map CallMemory.Action.primitive))
      inputs outputs entry finish bound := by
  intro before incoming healthy
  obtain ⟨after, ran, related, afterPeak, afterPorts, _⟩ :=
    LifetimeLeaseRefinement.run_on_ready_permuted saved later incoming.ports
      incoming.closed.ready incoming.closed.clock healthy.1
  apply PrimitiveCallMemoryPorts.execute incoming healthy ran (afterPorts.trans ports)
  · intro lease member
    have present := related.live.mem_iff.mp (List.mem_map.mpr ⟨lease, member, rfl⟩)
    simp only [LifetimeReadiness.normalize, LifetimeFraming.remembering] at present
    obtain ⟨original, originalMember, same⟩ := List.mem_map.mp present
    have busy := congrArg Lease.busyUntil same
    have bound := ready original originalMember
    change max entry original.busyUntil = max entry lease.busyUntil at busy
    omega
  · have same := related.clock
    change max entry after.lastStart = max entry final.lastStart at same
    omega
  · rw [afterPeak]
    exact max_le incoming.closed.localPeak peak

#verify_clean of_run
end FormalRV.QParamSpecSys.SavedPrimitiveRule
