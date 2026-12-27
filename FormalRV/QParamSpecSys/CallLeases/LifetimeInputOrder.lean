import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-!
# Caller input order under reordered local lease lists

This module keeps the caller's borrowed-key order when a local proof uses another lease-list order. The
lifetime interpreter only filters, updates and appends leases, so its protected input projection is
unchanged by private allocation and release (`privateOnly`, `advance_projected`, `run_projected`,
`returned_order`, `run_permuted`). Readiness and peaks still come from the canonical execution relation;
order alone supplies neither resource nor ownership proof.
-/
namespace FormalRV.QParamSpecSys.LifetimeInputOrder
open FormalRV.System.SysProg Lifetimes LifetimeLeaseRefinement
set_option autoImplicit false

def privateOnly (env : String → Nat) (inputs : List Key) (op : SysOp) : Prop :=
  ∀ key ∈ inputs, key ∉ releasedKeys env op ∧
    key ∉ allocationKeys env op ++ workspaceKeys env op

theorem advance_projected (timing : SysParams) (env : String → Nat) (inputs : List Key)
    (before : Ledger) (op : SysOp) (privateOps : privateOnly env inputs op) :
    ((advance timing env before op).live.map Lease.key).filter inputs.contains =
      (before.live.map Lease.key).filter inputs.contains := by
  rw [advance_live_keys, List.filter_append]
  have old : (((before.live.map Lease.key).filter
      (fun key ↦ !(releasedKeys env op).contains key)).filter inputs.contains) =
      (before.live.map Lease.key).filter inputs.contains := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro key _
    by_cases present : key ∈ inputs
    · simp [present, (privateOps key present).1]
    · simp [present]
  have new : (allocationKeys env op ++ workspaceKeys env op).filter inputs.contains = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro key opened
    intro belongs
    exact (privateOps key (List.contains_iff_mem.mp belongs)).2 opened
  rw [old, new, List.append_nil]

theorem run_projected {timing : SysParams} {env : String → Nat} {inputs : List Key}
    {ops : List SysOp} {before after : Ledger}
    (accepted : run timing env ops before = some after)
    (privateOps : ∀ op ∈ ops, privateOnly env inputs op) :
    (after.live.map Lease.key).filter inputs.contains =
      (before.live.map Lease.key).filter inputs.contains := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; rfl
  | cons op rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      rw [ih tail (fun child member ↦ privateOps child (by simp [member])),
        step_eq_advance first,
        advance_projected timing env inputs before op (privateOps op (by simp))]

theorem returned_order {timing : SysParams} {env : String → Nat} {inputs : List Key}
    {ops : List SysOp} {before after : Ledger}
    (accepted : run timing env ops before = some after)
    (privateOps : ∀ op ∈ ops, privateOnly env inputs op)
    (initialKeys : before.live.map Lease.key = inputs)
    (returned : (after.live.map Lease.key).Perm inputs) : after.live.map Lease.key = inputs := by
  have unchanged := run_projected accepted privateOps
  rw [initialKeys] at unchanged
  have left : (after.live.map Lease.key).filter inputs.contains = after.live.map Lease.key :=
    List.filter_eq_self.mpr fun key member ↦ List.contains_iff_mem.mpr (returned.mem_iff.mp member)
  have right : inputs.filter inputs.contains = inputs :=
    List.filter_eq_self.mpr fun key member ↦ List.contains_iff_mem.mpr member
  rwa [left, right] at unchanged

theorem run_permuted {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {reference final actual : Ledger} (accepted : run timing env ops reference = some final)
    (same : Equivalent actual reference) :
    ∃ result, run timing env ops actual = some result ∧ Equivalent result final := by
  induction ops generalizing reference actual with
  | nil => cases Option.some.inj accepted; exact ⟨actual, rfl, same⟩
  | cons op rest ih =>
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      have valid := same.valid (step_valid first)
      have step : Lifetimes.step timing env actual op =
          some (advance timing env actual op) := by simp only [Lifetimes.step, valid, ite_true]
      have next := same.advance timing env op
      rw [← step_eq_advance first] at next
      obtain ⟨result, ran, related⟩ := ih tail next
      exact ⟨result, by simp only [run, step, Option.bind_some, ran], related⟩

#verify_clean advance_projected
#verify_clean run_projected
#verify_clean returned_order
#verify_clean run_permuted
end FormalRV.QParamSpecSys.LifetimeInputOrder
