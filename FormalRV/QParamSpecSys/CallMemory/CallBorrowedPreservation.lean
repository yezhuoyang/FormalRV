import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract

/-!
# Borrowed storage stays live at every prefix

This module proves that borrowed storage remains live at every prefix (`step_preserves_key`,
`run_preserves_key`, `borrowed_at_prefix`), which justifies subtracting it from a local peak
(`private_length_bound`, `private_at_prefix`).
-/
namespace FormalRV.QParamSpecSys.CallBorrowedPreservation
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
set_option autoImplicit false

theorem step_preserves_key {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} {key : Key}
    (ran : step timing env before op = some after)
    (present : key ∈ before.live.map Lease.key)
    (notReleased : key ∉ releasedKeys env op) : key ∈ after.live.map Lease.key := by
  rw [step_eq_advance ran, advance_live_keys]
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨present, by simpa using! notReleased⟩)

theorem run_preserves_key {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp} {key : Key}
    (ran : run timing env ops before = some after)
    (present : key ∈ before.live.map Lease.key)
    (notReleased : ∀ op ∈ ops, key ∉ releasedKeys env op) :
    key ∈ after.live.map Lease.key := by
  induction ops generalizing before with
  | nil => cases Option.some.inj ran; exact present
  | cons op ops ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih rest (step_preserves_key first present (notReleased op (by simp)))
      (fun op member ↦ notReleased op (by simp [member]))

theorem borrowed_at_prefix {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (contract : Certificate timing env fields name start finish ops)
    {front rest : List SysOp} {middle : Ledger}
    (partition : ordered env ops = front ++ rest)
    (ran : run timing env front (initial (borrowed env (ordered env ops))) = some middle) :
    borrowed env (ordered env ops) ⊆ middle.live.map Lease.key := by
  intro key member
  apply run_preserves_key ran (by simpa [initial, List.map_map] using! member)
  intro op inFront released
  exact contract.no_borrowed_release (partition ▸ List.mem_append_left rest inFront)
    released member

/-- Distinct borrowed inputs occupy part of the local allocation; only the complement is private. -/
theorem private_length_bound (inputs : List Key) (ledger : Ledger) (peak : Nat)
    (distinct : inputs.Nodup) (present : inputs ⊆ ledger.live.map Lease.key)
    (bounded : ledger.live.length ≤ peak) :
    (retained inputs ledger).length ≤ peak - inputs.length := by
  have subset : inputs ⊆
      (ledger.live.filter (fun lease ↦ inputs.contains lease.key)).map Lease.key := by
    intro key member
    obtain ⟨lease, live, same⟩ := List.mem_map.mp (present member)
    exact List.mem_map.mpr ⟨lease, List.mem_filter.mpr ⟨live, by simpa [same]⟩, same⟩
  have counted := (List.subperm_of_subset distinct subset).length_le
  simp only [List.length_map] at counted
  have partition := List.length_eq_length_filter_add
    (l := ledger.live) (fun lease ↦ inputs.contains lease.key)
  unfold retained
  omega

theorem private_at_prefix {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (contract : Certificate timing env fields name start finish ops)
    {front rest : List SysOp} {middle : Ledger}
    (partition : ordered env ops = front ++ rest)
    (ran : run timing env front (initial (borrowed env (ordered env ops))) = some middle) :
    (retained (borrowed env (ordered env ops)) middle).length ≤
      contract.budget.qubits - (borrowed env (ordered env ops)).length :=
  private_length_bound _ _ _ (of_decide_eq_true contract.inputsUnique)
    (borrowed_at_prefix contract partition ran) (contract.prefix_bound partition ran)

#verify_clean step_preserves_key
#verify_clean run_preserves_key
#verify_clean borrowed_at_prefix
#verify_clean private_length_bound
#verify_clean private_at_prefix
end FormalRV.QParamSpecSys.CallBorrowedPreservation
