import FormalRV.QParamSpecSys.CallMemory.BorrowedExecution

/-! Recover exact caller ports from saved child contracts. Coverage needs one source occurrence
per input, rather than evaluating first-use inference over an expanded caller. Operation-list
membership is sufficient here because the separate execution theorem checks order and readiness. -/
namespace FormalRV.QParamSpecSys.BorrowedPortCoverage
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

theorem required {env : String → Nat} {ops : List SysOp} {key : Key}
    (borrowed : key ∈ CallLifetimeContract.borrowed env ops) :
    key ∈ ops.flatMap (fun op ↦ usedKeys env op ++ releasedKeys env op) := by
  induction ops with
  | nil => simp [CallLifetimeContract.borrowed] at borrowed
  | cons op rest ih =>
      rcases (BorrowedExecution.borrowed_cons env op rest key).mp borrowed with head | tail
      · exact List.mem_append_left _ head
      · exact List.mem_append_right _ (ih tail.1)

/-- A child exposes actual input use; the caller supplies only occurrence and allocation scope. -/
theorem from_child {env : String → Nat} {child caller : List SysOp} {key : Key}
    (borrowed : key ∈ CallLifetimeContract.borrowed env child) (occurs : child ⊆ caller)
    (unopened : key ∉ caller.flatMap (LifetimeFrame.opened env)) :
    key ∈ CallLifetimeContract.borrowed env caller := by
  apply BorrowedExecution.required_unopened ?_ unopened
  obtain ⟨op, present, used⟩ := List.mem_flatMap.mp (required borrowed)
  exact List.mem_flatMap.mpr ⟨op, occurs present, used⟩

/-- Composition through child ports preserves the exact canonical input set, not a superset. -/
theorem ports_of_children {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs : List Key} {after : Ledger}
    (ran : run timing env ops (initial inputs) = some after) (unique : inputs.Nodup)
    (coverage : ∀ key ∈ inputs, ∃ child : List SysOp,
      child ⊆ ops ∧ key ∈ CallLifetimeContract.borrowed env child)
    (unopened : ∀ key ∈ inputs, key ∉ ops.flatMap (LifetimeFrame.opened env)) :
    (CallLifetimeContract.borrowed env ops).Perm inputs := by
  apply BorrowedExecution.ports_of_run ran unique
  intro key present
  obtain ⟨child, occurs, used⟩ := coverage key present
  obtain ⟨op, member, required⟩ := List.mem_flatMap.mp (required used)
  exact ⟨List.mem_flatMap.mpr ⟨op, occurs member, required⟩, unopened key present⟩

/-- Membership coverage is unaffected by the canonical chronological permutation. -/
theorem ordered_child {env : String → Nat} {child caller : List SysOp}
    (occurs : child ⊆ caller) :
    CallLifetimeContract.ordered env child ⊆ CallLifetimeContract.ordered env caller := by
  intro op member
  exact (CallLifetimeContract.ordered_perm env caller).mem_iff.mpr
    (occurs ((CallLifetimeContract.ordered_perm env child).mem_iff.mp member))

#verify_clean required
#verify_clean from_child
#verify_clean ports_of_children
#verify_clean ordered_child
end FormalRV.QParamSpecSys.BorrowedPortCoverage
