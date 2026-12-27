import FormalRV.QParamSpecSys.Execution.LifetimeFraming

/-!
# Local runs with inputs ready before call entry

This module reuses a canonical local run with inputs that became ready before a nonzero call entry.
`normalize` resets readiness to the entry time (`available_normalize`, `validStep_normalize`,
`advance_normalize`, `run_of_normalize`, `normalized_peak`, `normalized_keys`, `normalize_initial`), and
`run_on_ready_inputs` is the main result.
-/
namespace FormalRV.QParamSpecSys.LifetimeReadiness
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

/-- Forget only readiness and clock differences strictly before the entry time. -/
def normalize (entry : Nat) (state : Ledger) : Ledger :=
  ⟨state.live.map (fun lease ↦ {lease with busyUntil := max entry lease.busyUntil}),
    state.peak, max entry state.lastStart⟩

theorem available_normalize (entry time : Nat) (state : Ledger) (key : Key)
    (later : entry ≤ time) :
    available (normalize entry state) time key = available state time key := by
  simp [available, normalize, List.any_map, Function.comp_def, later]

theorem validStep_normalize (entry : Nat) (timing : SysParams) (env : String → Nat)
    (state : Ledger) (op : SysOp) (later : entry ≤ op.startAt.toNs env) :
    validStep timing env (normalize entry state) op = validStep timing env state op := by
  have ready : available (normalize entry state) (op.startAt.toNs env) =
      available state (op.startAt.toNs env) := by
    funext key
    exact available_normalize entry _ state key later
  simp only [validStep, ready]
  simp [normalize, List.any_map, Function.comp_def, later]

theorem advance_normalize (entry : Nat) (timing : SysParams) (env : String → Nat)
    (state : Ledger) (op : SysOp) (later : entry ≤ op.startAt.toNs env) :
    advance timing env (normalize entry state) op =
      normalize entry (advance timing env state op) := by
  have finish : entry ≤ op.startAt.toNs env + opHoldNsAt timing env op.kind := by omega
  simp [advance, normalize, List.filter_map, List.map_map, Function.comp_def,
    List.map_append, apply_ite, max_eq_right later, max_eq_right finish]

/-- Transfer execution, without assuming that execution from the actual ledger already succeeds. -/
theorem run_of_normalize {entry : Nat} {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {reference final actual : Ledger}
    (accepted : run timing env ops reference = some final)
    (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env)
    (same : normalize entry actual = normalize entry reference) :
    ∃ result, run timing env ops actual = some result ∧
      normalize entry result = normalize entry final := by
  induction ops generalizing reference actual with
  | nil =>
    cases Option.some.inj accepted
    exact ⟨actual, rfl, same⟩
  | cons op rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
    have start := later op (by simp)
    have admitted : validStep timing env actual op = true := by
      rw [← validStep_normalize entry timing env actual op start, same,
        validStep_normalize entry timing env reference op start]
      exact step_valid first
    have stepActual : step timing env actual op = some (advance timing env actual op) := by
      simp [step, admitted]
    have nextSame : normalize entry (advance timing env actual op) = normalize entry next := by
      rw [← advance_normalize entry timing env actual op start, same,
        advance_normalize entry timing env reference op start, ← step_eq_advance first]
    obtain ⟨result, ran, equal⟩ := ih tail (fun op member ↦ later op (by simp [member])) nextSame
    exact ⟨result, by simp only [run, stepActual, Option.bind_some, ran], equal⟩

theorem normalized_peak {entry : Nat} {actual reference : Ledger}
    (same : normalize entry actual = normalize entry reference) : actual.peak = reference.peak := by
  have equal := congrArg Ledger.peak same
  exact equal

theorem normalized_keys {entry : Nat} {actual reference : Ledger}
    (same : normalize entry actual = normalize entry reference) :
    actual.live.map Lease.key = reference.live.map Lease.key := by
  simpa [normalize, List.map_map, Function.comp_def] using!
    congrArg (fun ledger ↦ ledger.live.map Lease.key) same

/-- Real inputs may retain arbitrary readiness history before entry, and an earlier peak. -/
theorem normalize_initial (entry : Nat) (actual : Ledger) (inputs : List Key)
    (keys : actual.live.map Lease.key = inputs)
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ entry)
    (clock : actual.lastStart ≤ entry) (peak : inputs.length ≤ actual.peak) :
    normalize entry actual = normalize entry
      (LifetimeFraming.remembering actual.peak (initial inputs)) := by
  have live : actual.live.map (fun lease ↦
      {lease with busyUntil := max entry lease.busyUntil}) =
      inputs.map (fun key ↦ (⟨key, entry⟩ : Lease)) := by
    rw [← keys, List.map_map]
    apply List.map_congr_left
    intro lease member
    simp [max_eq_left (ready lease member)]
  simp [normalize, LifetimeFraming.remembering, initial, live, List.map_map,
    Function.comp_def, max_eq_left clock, max_eq_left peak]

/-- Execute a proved local trace on real ready inputs; its peak includes the caller's history. -/
theorem run_on_ready_inputs {entry : Nat} {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {inputs : List Key} {final actual : Ledger}
    (accepted : run timing env ops (initial inputs) = some final)
    (later : ∀ op ∈ ops, entry ≤ op.startAt.toNs env)
    (keys : actual.live.map Lease.key = inputs)
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ entry)
    (clock : actual.lastStart ≤ entry) (peak : inputs.length ≤ actual.peak) :
    ∃ result, run timing env ops actual = some result ∧
      normalize entry result = normalize entry (LifetimeFraming.remembering actual.peak final) ∧
      result.peak = max actual.peak final.peak ∧
      result.live.map Lease.key = final.live.map Lease.key := by
  obtain ⟨result, ran, same⟩ := run_of_normalize
    (LifetimeFraming.run_remembering accepted actual.peak) later
    (normalize_initial entry actual inputs keys ready clock peak)
  have finalKeys := normalized_keys same
  exact ⟨result, ran, same, normalized_peak same, finalKeys⟩

#verify_clean normalize_initial
#verify_clean run_on_ready_inputs
#verify_clean available_normalize
#verify_clean validStep_normalize
#verify_clean advance_normalize
#verify_clean run_of_normalize
#verify_clean normalized_peak
#verify_clean normalized_keys
end FormalRV.QParamSpecSys.LifetimeReadiness
