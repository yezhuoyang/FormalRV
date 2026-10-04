import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-! Reuse an accepted local execution when its input identities are listed in a different order.
The existing lease-refinement theorem supplies execution, readiness, peak and private-return
evidence. The result is computable through the canonical interpreter; proving its existence and
resource facts does not re-evaluate the instruction trace or use noncomputable choice. -/
namespace FormalRV.QParamSpecSys.LifetimePermutedInputs
open FormalRV.System.SysProg Lifetimes LifetimeLeaseRefinement
set_option autoImplicit false

theorem normalize_zero (ledger : Ledger) : LifetimeReadiness.normalize 0 ledger = ledger := by
  cases ledger
  simp [LifetimeReadiness.normalize]

structure Result (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (inputs referenceInputs : List Key) (referenceEnd : Ledger) where
  ledger : Ledger
  executed : run timing env ops (initial inputs) = some ledger
  equivalent : Equivalent ledger (LifetimeFraming.remembering inputs.length referenceEnd)
  peak : ledger.peak = max inputs.length referenceEnd.peak
  returned : (ledger.live.map Lease.key).Perm (referenceEnd.live.map Lease.key)
  privateReturns : CallLifetimeContract.retained referenceInputs ledger =
    CallLifetimeContract.retained referenceInputs referenceEnd

/-- An exact permutation changes input order only; every lease keeps its readiness and identity. -/
def transport {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs referenceInputs : List Key} {referenceEnd : Ledger}
    (accepted : run timing env ops (initial referenceInputs) = some referenceEnd)
    (order : inputs.Perm referenceInputs) : Result timing env ops inputs referenceInputs referenceEnd := by
  have keys : ((initial inputs).live.map Lease.key).Perm referenceInputs := by
    simp only [initial, List.map_map, Function.comp_def]
    change (inputs.map id).Perm referenceInputs
    simpa only [List.map_id] using order
  have ready : ∀ lease ∈ (initial inputs).live, lease.busyUntil ≤ 0 := by
    intro lease member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_refl 0
  have witness := run_on_ready_permuted (entry := 0) accepted
    (fun _ _ ↦ Nat.zero_le _) keys ready (Nat.le_refl 0) (initial_live_le_peak inputs)
  have succeeds : (run timing env ops (initial inputs)).isSome = true := by
    obtain ⟨result, ran, _⟩ := witness
    simp only [ran, Option.isSome_some]
  let ledger := (run timing env ops (initial inputs)).get succeeds
  have executed : run timing env ops (initial inputs) = some ledger :=
    (Option.some_get succeeds).symm
  have facts : Equivalent ledger (LifetimeFraming.remembering inputs.length referenceEnd) ∧
      ledger.peak = max inputs.length referenceEnd.peak ∧
      (ledger.live.map Lease.key).Perm (referenceEnd.live.map Lease.key) ∧
      CallLifetimeContract.retained referenceInputs ledger =
        CallLifetimeContract.retained referenceInputs referenceEnd := by
    obtain ⟨result, ran, related, peak, returned, privateReturns⟩ := witness
    have same : ledger = result := Option.some.inj (executed.symm.trans ran)
    subst result
    refine ⟨?_, peak, returned, privateReturns⟩
    simpa only [Related, normalize_zero, initial] using related
  exact ⟨ledger, executed, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2⟩

theorem exact_peak {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs referenceInputs : List Key} {referenceEnd : Ledger}
    (accepted : run timing env ops (initial referenceInputs) = some referenceEnd)
    (order : inputs.Perm referenceInputs) :
    (transport accepted order).ledger.peak = referenceEnd.peak := by
  have lower : inputs.length ≤ referenceEnd.peak := by
    rw [order.length_eq]
    exact run_peak_mono accepted
  rw [(transport accepted order).peak, Nat.max_eq_right lower]

theorem readiness {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs referenceInputs : List Key} {referenceEnd : Ledger}
    (accepted : run timing env ops (initial referenceInputs) = some referenceEnd)
    (order : inputs.Perm referenceInputs) (finish : Nat)
    (ready : referenceEnd.live.all (fun lease ↦ decide (lease.busyUntil ≤ finish)) = true) :
    (transport accepted order).ledger.live.all
      (fun lease ↦ decide (lease.busyUntil ≤ finish)) = true := by
  have same := (transport accepted order).equivalent.live
  rw [same.all_eq]
  exact ready

theorem retained_order (inputs referenceInputs : List Key) (order : inputs.Perm referenceInputs)
    (ledger : Ledger) : CallLifetimeContract.retained inputs ledger =
      CallLifetimeContract.retained referenceInputs ledger := by
  unfold CallLifetimeContract.retained
  simp only [order.contains_eq]

theorem private_returns {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs referenceInputs : List Key} {referenceEnd : Ledger}
    (accepted : run timing env ops (initial referenceInputs) = some referenceEnd)
    (order : inputs.Perm referenceInputs) :
    CallLifetimeContract.retained inputs (transport accepted order).ledger =
      CallLifetimeContract.retained referenceInputs referenceEnd := by
  rw [retained_order inputs referenceInputs order]
  exact (transport accepted order).privateReturns

theorem inputs_preserved {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs referenceInputs : List Key} {referenceEnd : Ledger}
    (accepted : run timing env ops (initial referenceInputs) = some referenceEnd)
    (order : inputs.Perm referenceInputs)
    (preserved : CallLifetimeContract.preservesInputs env referenceInputs ops referenceEnd = true) :
    CallLifetimeContract.preservesInputs env inputs ops (transport accepted order).ledger = true := by
  have live := (transport accepted order).equivalent.live
  unfold CallLifetimeContract.preservesInputs
  simp_rw [order.contains_eq, live.any_eq]
  rw [order.all_eq]
  exact preserved

#verify_clean normalize_zero
#verify_clean transport
#verify_clean exact_peak
#verify_clean readiness
#verify_clean retained_order
#verify_clean private_returns
#verify_clean inputs_preserved
end FormalRV.QParamSpecSys.LifetimePermutedInputs
