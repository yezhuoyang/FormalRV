import FormalRV.QParamSpecSys.CallMemory.BorrowedInference

/-! Infer the set of borrowed ports from saved execution facts, without running first-use
inference over a large trace. Successful execution excludes undeclared inputs; coverage of
never-allocated required keys proves the converse. The result is the exact canonical input
set, not a permissive superset of borrowed qubits. -/
namespace FormalRV.QParamSpecSys.BorrowedExecution
open FormalRV.System.SysProg Lifetimes BorrowedInference
set_option autoImplicit false

private theorem erase_unique (keys acc : List Key) (distinct : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) keys acc).Nodup := by
  induction keys generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using distinct
  | cons key rest ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ distinct
      · rename_i absent
        apply ih
        refine List.nodup_cons.mpr ⟨?_, distinct⟩
        intro member
        have present := List.any_eq_true.mpr ⟨key, member, beq_self_eq_true key⟩
        rw [absent] at present
        contradiction

theorem keys_unique (keys : List Key) : keys.eraseDups.Nodup :=
  erase_unique keys [] (by simp)

theorem borrowed_cons (env : String → Nat) (op : SysOp) (rest : List SysOp) (key : Key) :
    key ∈ CallLifetimeContract.borrowed env (op :: rest) ↔
      key ∈ usedKeys env op ++ releasedKeys env op ∨
        key ∈ CallLifetimeContract.borrowed env rest ∧ key ∉ LifetimeFrame.opened env op := by
  have single : infer env [op] = leaf env op := by simp [infer, scan]
  rw [borrowed_exact, show op :: rest = [op] ++ rest from rfl, infer_append, single]
  simp [borrowed_exact, join, leaf, or_assoc]

/-- Every inferred external use belongs to the actual incoming allocation. -/
theorem subset_of_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (ran : run timing env ops before = some after) :
    ∀ key ∈ CallLifetimeContract.borrowed env ops, key ∈ before.live.map Lease.key := by
  induction ops generalizing before with
  | nil => simp [CallLifetimeContract.borrowed]
  | cons op rest ih =>
      cases stepRan : step timing env before op with
      | none => simp [run, stepRan] at ran
      | some next =>
          have tailRan : run timing env rest next = some after := by
            simpa only [run, stepRan, Option.bind_some] using ran
          intro key member
          rcases (borrowed_cons env op rest key).mp member with used | ⟨borrowed, notOpened⟩
          · obtain ⟨lease, present, same, _⟩ := step_owned_ready stepRan used
            exact List.mem_map.mpr ⟨lease, present, same⟩
          · have live := ih tailRan key borrowed
            rw [step_eq_advance stepRan, advance_live_keys] at live
            rcases List.mem_append.mp live with old | opened
            · exact (List.mem_filter.mp old).1
            · exact False.elim (notOpened opened)

/-- A required identity absent from all local allocations must be a borrowed input. -/
theorem required_unopened {env : String → Nat} {ops : List SysOp} {key : Key}
    (used : key ∈ ops.flatMap (fun op ↦ usedKeys env op ++ releasedKeys env op))
    (unopened : key ∉ ops.flatMap (LifetimeFrame.opened env)) :
    key ∈ CallLifetimeContract.borrowed env ops := by
  induction ops with
  | nil => simp at used
  | cons op rest ih =>
      apply (borrowed_cons env op rest key).mpr
      rcases List.mem_append.mp used with head | tail
      · exact Or.inl head
      · exact Or.inr ⟨ih tail (fun present ↦ unopened (List.mem_append_right _ present)),
          fun present ↦ unopened (List.mem_append_left _ present)⟩

/-- The canonical scanner is unique, so set coverage suffices for the required port permutation.
No caller has to reconstruct first-use order or evaluate a deduplication over the full trace. -/
theorem ports_of_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs : List Key} {after : Ledger}
    (ran : run timing env ops (initial inputs) = some after) (unique : inputs.Nodup)
    (coverage : ∀ key ∈ inputs,
      key ∈ ops.flatMap (fun op ↦ usedKeys env op ++ releasedKeys env op) ∧
      key ∉ ops.flatMap (LifetimeFrame.opened env)) :
    (CallLifetimeContract.borrowed env ops).Perm inputs := by
  have distinct : (CallLifetimeContract.borrowed env ops).Nodup :=
    erase_unique _ [] (by simp)
  apply (List.perm_ext_iff_of_nodup distinct unique).mpr
  intro key
  constructor
  · intro member
    simpa [initial] using subset_of_run ran key member
  · intro member
    exact required_unopened (coverage key member).1 (coverage key member).2

#verify_clean keys_unique
#verify_clean borrowed_cons
#verify_clean subset_of_run
#verify_clean required_unopened
#verify_clean ports_of_run
end FormalRV.QParamSpecSys.BorrowedExecution
