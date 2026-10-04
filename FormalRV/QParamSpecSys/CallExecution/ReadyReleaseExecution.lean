import FormalRV.QParamSpecSys.CallExecution.ReadyPortExecution
import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-! Reuse a cleanup suffix that returns all of its private input leases. Foreign caller
leases, allocation order and the historical peak are preserved without replaying the caller. -/
namespace FormalRV.QParamSpecSys.ReadyReleaseExecution
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem enter {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs foreign : List Key} {localAfter memory : Ledger} {history : Protocol.State}
    {entry finish bound : Nat}
    (localRun : run timing env ops (initial inputs) = some localAfter)
    (empty : localAfter.live = []) (localPeak : localAfter.peak ≤ inputs.length)
    (localClock : localAfter.lastStart ≤ finish) (elapsed : entry ≤ finish)
    (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env)
    (apart : LifetimeFraming.apart env (initial foreign).live ops)
    (before : ReadyPortExecution.Boundary (foreign ++ inputs) entry bound memory history) :
    ∃ after, run timing env ops memory = some after ∧
      (after.live.map Lease.key).Perm foreign ∧ after.peak ≤ bound ∧
      (∀ lease ∈ after.live, lease.busyUntil ≤ finish) ∧ after.lastStart ≤ finish := by
  let reference := LifetimeFraming.framed (initial foreign).live localAfter
  have framed : run timing env ops (initial (foreign ++ inputs)) = some reference := by
    simpa only [reference, LifetimeFraming.framed, initial, List.map_append,
      List.length_append, List.length_map] using LifetimeFraming.run_framed localRun apart
  obtain ⟨after, ran, related, peak, ports, _⟩ :=
    LifetimeLeaseRefinement.run_on_ready_permuted framed later before.ports
      before.ready.ready before.ready.memoryClock (by simpa using before.ready.sane)
  have output : (after.live.map Lease.key).Perm foreign := by
    simpa only [reference, LifetimeFraming.framed, empty, List.append_nil, initial,
      List.map_map, Function.comp_def, List.map_id'] using ports
  have enough : foreign.length + inputs.length ≤ memory.peak := by
    have count := before.ports.length_eq
    have sane := before.ready.sane
    simp only [List.length_append] at count
    omega
  have referencePeak : reference.peak ≤ memory.peak := by
    change (initial foreign).live.length + localAfter.peak ≤ _
    simp only [initial, List.length_map]
    omega
  refine ⟨after, ran, output, ?_, ?_, ?_⟩
  · rw [peak, max_eq_left referencePeak]
    exact before.ready.peak
  · intro lease member
    have present := related.live.mem_iff.mp (List.mem_map.mpr ⟨lease, member, rfl⟩)
    simp only [LifetimeReadiness.normalize, LifetimeFraming.remembering, reference,
      LifetimeFraming.framed, empty, List.append_nil, initial, List.map_map,
      Function.comp_def] at present
    obtain ⟨key, _, same⟩ := List.mem_map.mp present
    have busy := congrArg Lease.busyUntil same
    change max entry 0 = max entry lease.busyUntil at busy
    omega
  · have clock := related.clock
    change max entry after.lastStart = max entry localAfter.lastStart at clock
    omega

theorem closed {memory : Ledger} {ports : List Key}
    (returned : (memory.live.map Lease.key).Perm ports)
    (dataOnly : ∀ key ∈ ports, key.1 = .data) : VerifiedResources.closed memory = true := by
  apply List.all_eq_true.mpr
  intro lease member
  exact beq_iff_eq.mpr (dataOnly lease.key
    (returned.mem_iff.mp (List.mem_map.mpr ⟨lease, member, rfl⟩)))

#verify_clean enter
#verify_clean closed
end FormalRV.QParamSpecSys.ReadyReleaseExecution
