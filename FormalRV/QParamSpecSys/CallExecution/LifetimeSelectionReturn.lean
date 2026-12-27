import FormalRV.QParamSpecSys.CallExecution.LifetimeSelection
import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
# Closing a lifetime selection when the data register returns

This module closes a selected lifetime derivation when the caller's data register is returned. Lease
order is recovered from the canonical interpreter's protected-input theorem (`ordered_eq`,
`returned_run`), which avoids rechecking every physical instruction against the entire caller register.
`privateData`, `private_data` and `data_run` handle private data operations.
-/
namespace FormalRV.QParamSpecSys.LifetimeSelectionReturn
open FormalRV.System.SysProg Lifetimes LifetimeSelection
set_option autoImplicit false

theorem ordered_eq {left right : List Lease} (same : left.Perm right)
    (keys : left.map Lease.key = right.map Lease.key)
    (unique : (right.map Lease.key).Nodup) : left = right := by
  induction left generalizing right with
  | nil => exact same.nil_eq
  | cons head tail ih =>
      cases right with
      | nil => exact same.eq_nil
      | cons other rest =>
          have first := (List.cons.inj keys).1
          have belongs : head ∈ other :: rest := same.mem_iff.mp (by simp)
          have equal := List.inj_on_of_nodup_map unique belongs (by simp) first
          subst other
          exact congrArg (List.cons head) (ih (List.Perm.cons_inv same)
            (List.cons.inj keys).2 (List.nodup_cons.mp unique).2)

/-- Protected caller identities plus exact returned order recover the exact canonical ledger. -/
theorem returned_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} {inputs : List Key}
    (checked : Derivation timing env ops before after)
    (privateOps : ∀ op ∈ ops, LifetimeInputOrder.privateOnly env inputs op)
    (initialKeys : before.live.map Lease.key = inputs)
    (finalKeys : after.live.map Lease.key = inputs) (unique : inputs.Nodup) :
    run timing env ops before = some after := by
  obtain ⟨result, ran, related⟩ := exists_run checked
  have returned : (result.live.map Lease.key).Perm inputs := by
    rw [← finalKeys]
    exact related.live.map Lease.key
  have order := LifetimeInputOrder.returned_order ran privateOps initialKeys returned
  have live := ordered_eq related.live (order.trans finalKeys.symm) (finalKeys ▸ unique)
  have equal : result = after := by
    cases result
    cases after
    simp only [Ledger.mk.injEq]
    exact ⟨live, related.peak, related.clock⟩
  rwa [equal] at ran

def privateData (env : String → Nat) (op : SysOp) : Bool :=
  (releasedKeys env op ++ allocationKeys env op ++ workspaceKeys env op).all
    fun key ↦ key.1 != .data

theorem private_data {env : String → Nat} {ops : List SysOp} (width : Nat)
    (checked : ops.all (privateData env) = true) :
    ∀ op ∈ ops, LifetimeInputOrder.privateOnly env (VerifiedResources.dataInputs width) op := by
  intro op member key input
  have register : key.1 = .data := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp input
    rfl
  have outside := List.all_eq_true.mp (List.all_eq_true.mp checked op member)
  constructor
  · intro freed
    have bad := outside key (by simp [freed])
    simp [register] at bad
  · intro opened
    have bad := outside key (by simpa only [List.mem_append, or_assoc] using! Or.inr opened)
    simp [register] at bad

theorem data_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {after : Ledger} {width : Nat}
    (checked : Derivation timing env ops (initial (VerifiedResources.dataInputs width)) after)
    (privateOps : ops.all (privateData env) = true)
    (finalKeys : after.live.map Lease.key = VerifiedResources.dataInputs width) :
    run timing env ops (initial (VerifiedResources.dataInputs width)) = some after :=
  returned_run checked (private_data width privateOps)
    (by simp [initial, List.map_map, Function.comp_def]) finalKeys
    (of_decide_eq_true (VerifiedResources.dataInputs_unique width))

#verify_clean ordered_eq
#verify_clean returned_run
#verify_clean private_data
#verify_clean data_run
end FormalRV.QParamSpecSys.LifetimeSelectionReturn
