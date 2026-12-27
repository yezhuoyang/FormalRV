import FormalRV.QParamSpecSys.CallLeases.CallEntryReadiness

/-!
# Canonical execution up to lease order

This module relates canonical execution up to lease order, with exact private leases after call entry.
`Equivalent` and `Related` are the relations, preserved by `Equivalent.advance` and `run_related`;
`private_advance`, `advance_private_equal` and `run_private_equal` keep private leases exact, and
`run_on_ready_permuted` is the main transport result.
-/
namespace FormalRV.QParamSpecSys.LifetimeLeaseRefinement
open FormalRV.System.SysProg Lifetimes LifetimeReadiness
set_option autoImplicit false

structure Equivalent (actual reference : Ledger) : Prop where
  live : actual.live.Perm reference.live
  peak : actual.peak = reference.peak
  clock : actual.lastStart = reference.lastStart

theorem Equivalent.valid {actual reference : Ledger} (same : Equivalent actual reference)
    {timing : SysParams} {env : String → Nat} {op : SysOp}
    (checked : validStep timing env reference op = true) :
    validStep timing env actual op = true := by
  apply LifetimeFrame.validStep_of_local_agreement checked
  · rw [same.clock]
    simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact checked.1.1.1.1.2
  · intro key member
    exact same.live.any_eq.symm
  · intro key member
    exact same.live.any_eq.symm

theorem Equivalent.advance {actual reference : Ledger} (same : Equivalent actual reference)
    (timing : SysParams) (env : String → Nat) (op : SysOp) :
    Equivalent (Lifetimes.advance timing env actual op)
      (Lifetimes.advance timing env reference op) := by
  have live := LifetimeInterleaving.advance_live_perm timing env op same.live
  refine ⟨live, ?_, rfl⟩
  change max actual.peak (Lifetimes.advance timing env actual op).live.length =
    max reference.peak (Lifetimes.advance timing env reference op).live.length
  rw [same.peak, live.length_eq]

/-- Retain actual clocks and historical peaks while allowing arbitrary lease-list order. -/
def Related (entry : Nat) (actual reference : Ledger) : Prop :=
  Equivalent (LifetimeReadiness.normalize entry actual)
    (LifetimeReadiness.normalize entry reference)

theorem run_related {entry : Nat} {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {reference final actual : Ledger}
    (accepted : run timing env ops reference = some final)
    (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env)
    (same : Related entry actual reference) :
    ∃ result, run timing env ops actual = some result ∧ Related entry result final := by
  induction ops generalizing reference actual with
  | nil =>
    cases Option.some.inj accepted
    exact ⟨actual, rfl, same⟩
  | cons op rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
    have start := later op (by simp)
    have refValid :
        validStep timing env (LifetimeReadiness.normalize entry reference) op = true := by
      rw [validStep_normalize entry timing env reference op start]
      exact step_valid first
    have actualValid : validStep timing env actual op = true := by
      rw [← validStep_normalize entry timing env actual op start]
      exact same.valid refValid
    have stepped : step timing env actual op = some (Lifetimes.advance timing env actual op) := by
      simp [step, actualValid]
    have nextSame := same.advance timing env op
    rw [advance_normalize entry timing env actual op start,
      advance_normalize entry timing env reference op start, ← step_eq_advance first] at nextSame
    obtain ⟨result, ran, equal⟩ := ih tail (fun op member ↦ later op (by simp [member])) nextSame
    exact ⟨result, by simp only [run, stepped, Option.bind_some, ran], equal⟩

theorem related_initial (entry : Nat) (actual : Ledger) (inputs : List Key)
    (keys : (actual.live.map Lease.key).Perm inputs)
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ entry)
    (clock : actual.lastStart ≤ entry) (sane : actual.live.length ≤ actual.peak) :
    Related entry actual (LifetimeFraming.remembering actual.peak (initial inputs)) := by
  have peak : inputs.length ≤ actual.peak := by
    rw [← keys.length_eq, List.length_map]
    exact sane
  have actualNormalized := normalize_initial entry actual (actual.live.map Lease.key) rfl
    ready clock (by simpa using! sane)
  constructor
  · rw [actualNormalized]
    simpa [LifetimeReadiness.normalize, LifetimeFraming.remembering, initial, List.map_map,
      Function.comp_def] using!
      keys.map (fun key ↦ (⟨key, entry⟩ : Lease))
  · simp [LifetimeReadiness.normalize, LifetimeFraming.remembering, initial, max_eq_left peak]
  · simp [LifetimeReadiness.normalize, LifetimeFraming.remembering, initial, max_eq_left clock]

/-- A private step depends only on existing private leases and the same instruction payload. -/
theorem private_advance (inputs : List Key) (timing : SysParams) (env : String → Nat)
    (state : Ledger) (op : SysOp) :
    CallLifetimeContract.retained inputs (Lifetimes.advance timing env state op) =
      ((CallLifetimeContract.retained inputs state).filter
        (fun lease ↦ !(releasedKeys env op).contains lease.key)).map (fun lease ↦
        if (usedKeys env op).contains lease.key then
          {lease with busyUntil := op.startAt.toNs env + opHoldNsAt timing env op.kind}
        else lease) ++
      (((allocationKeys env op ++ workspaceKeys env op).map (fun key ↦
        (⟨key, op.startAt.toNs env + opHoldNsAt timing env op.kind⟩ : Lease))).filter
          (fun lease ↦ !inputs.contains lease.key)) := by
  simp [CallLifetimeContract.retained, Lifetimes.advance, List.filter_append, List.filter_map,
    List.filter_filter, Function.comp_def, apply_ite, Bool.and_comm]

theorem advance_private_equal {inputs : List Key} {actual reference : Ledger}
    (same : CallLifetimeContract.retained inputs actual =
      CallLifetimeContract.retained inputs reference)
    (timing : SysParams) (env : String → Nat) (op : SysOp) :
    CallLifetimeContract.retained inputs (Lifetimes.advance timing env actual op) =
      CallLifetimeContract.retained inputs (Lifetimes.advance timing env reference op) := by
  rw [private_advance, private_advance, same]

/-- Exact private leases survive different borrowed histories and input-list orders. -/
theorem run_private_equal {inputs : List Key} {actual reference actualEnd referenceEnd : Ledger}
    {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    (same : CallLifetimeContract.retained inputs actual =
      CallLifetimeContract.retained inputs reference)
    (actualRun : run timing env ops actual = some actualEnd)
    (referenceRun : run timing env ops reference = some referenceEnd) :
    CallLifetimeContract.retained inputs actualEnd =
      CallLifetimeContract.retained inputs referenceEnd := by
  induction ops generalizing actual reference with
  | nil =>
    cases Option.some.inj actualRun
    cases Option.some.inj referenceRun
    exact same
  | cons op rest ih =>
    obtain ⟨a, astep, atail⟩ := Option.bind_eq_some_iff.mp actualRun
    obtain ⟨b, bstep, btail⟩ := Option.bind_eq_some_iff.mp referenceRun
    apply ih _ atail btail
    rw [step_eq_advance astep, step_eq_advance bstep]
    exact advance_private_equal same timing env op

theorem initial_private_from_keys {inputs : List Key} {actual : Ledger}
    (keys : (actual.live.map Lease.key).Perm inputs) :
    CallLifetimeContract.retained inputs actual = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro lease member
  have input := keys.mem_iff.mp (List.mem_map.mpr ⟨lease, member, rfl⟩)
  simp [input]

/-- Construct actual execution from a local proof, with input order and history hidden. -/
theorem run_on_ready_permuted {entry : Nat} {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {inputs : List Key} {referenceEnd actual : Ledger}
    (accepted : run timing env ops (initial inputs) = some referenceEnd)
    (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env)
    (keys : (actual.live.map Lease.key).Perm inputs)
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ entry)
    (clock : actual.lastStart ≤ entry) (sane : actual.live.length ≤ actual.peak) :
    ∃ result, run timing env ops actual = some result ∧
      Related entry result (LifetimeFraming.remembering actual.peak referenceEnd) ∧
      result.peak = max actual.peak referenceEnd.peak ∧
      (result.live.map Lease.key).Perm (referenceEnd.live.map Lease.key) ∧
      CallLifetimeContract.retained inputs result =
        CallLifetimeContract.retained inputs referenceEnd := by
  obtain ⟨result, ran, related⟩ := run_related
    (LifetimeFraming.run_remembering accepted actual.peak) later
    (related_initial entry actual inputs keys ready clock sane)
  have peak : result.peak = max actual.peak referenceEnd.peak := related.peak
  have finalKeys := related.live.map Lease.key
  simp only [LifetimeReadiness.normalize, LifetimeFraming.remembering, List.map_map,
    Function.comp_def] at finalKeys
  have empty : CallLifetimeContract.retained inputs actual =
      CallLifetimeContract.retained inputs (initial inputs) := by
    rw [initial_private_from_keys keys, CallEntryReadiness.initial_private_empty]
  exact ⟨result, ran, related, peak, finalKeys, run_private_equal empty ran accepted⟩

#verify_clean initial_private_from_keys
#verify_clean run_on_ready_permuted
#verify_clean Equivalent.valid
#verify_clean Equivalent.advance
#verify_clean run_related
#verify_clean related_initial
#verify_clean private_advance
#verify_clean advance_private_equal
#verify_clean run_private_equal
end FormalRV.QParamSpecSys.LifetimeLeaseRefinement
