import FormalRV.QParamSpecSys.Execution.Lifetimes

namespace FormalRV.QParamSpecSys.Lifetimes.Tests

open FormalRV.System.SysProg FormalRV.QEC.Parametric

private def timing : SysParams := ⟨1, 2, 3, 5, 7, 11, 13, 1⟩
private def env : String → Nat := fun _ ↦ 0

private def alloc (base count t : Nat) : SysOp :=
  { kind := .requestAncilla (.lit count), qubits := [Site.ancAt (.lit base)]
    startAt := ⟨.lit t, .ns⟩ }

private def release (base count t : Nat) : SysOp :=
  { kind := .releaseAncilla (.lit count), qubits := [Site.ancAt (.lit base)]
    startAt := ⟨.lit t, .ns⟩ }

private def measure (base t : Nat) : SysOp :=
  { kind := .measure 0, qubits := [Site.ancAt (.lit base)], startAt := ⟨.lit t, .ns⟩ }

private def gate (base t : Nat) : SysOp :=
  { kind := .gate1q 0, qubits := [Site.ancAt (.lit base)], startAt := ⟨.lit t, .ns⟩ }

private def magic : SysOp :=
  { kind := .requestMagic 0, qubits := [Site.ancAt (.lit 0)], startAt := ⟨.lit 5, .ns⟩
    work := [⟨.anc, .lit 1, some (.lit 4), none⟩] }

/-- Allocation is required even when the physical machine has spare space. -/
theorem use_without_allocation_refused :
    run timing env [gate 0 0] (initial []) = none := by decide

/-- Reset must finish before an allocation can be used or released. -/
theorem allocation_latency_is_enforced :
    run timing env [alloc 0 1 0, gate 0 4] (initial []) = none ∧
      run timing env [alloc 0 1 0, release 0 1 4] (initial []) = none := by decide

/-- An unrelated release cannot decrement another allocation's physical demand. -/
theorem wrong_release_refused :
    run timing env [alloc 0 1 0, release 1 1 5] (initial []) = none := by decide

theorem double_release_refused :
    run timing env [alloc 0 1 0, release 0 1 5, release 0 1 5] (initial []) = none := by
  decide

/-- The count cannot claim one width while the named inclusive range releases another. -/
theorem false_release_count_refused :
    run timing env [alloc 0 2 0,
      { (release 0 3 5) with qubits := [⟨.anc, .lit 0, some (.lit 1), none⟩] }]
      (initial []) = none := by decide

/-- Measurement alone leaves its ancilla reserved; the subsequent explicit release frees it. -/
theorem measurement_preserves_ownership :
    (run timing env [alloc 0 1 0, measure 0 5] (initial [])).map
      (fun L ↦ L.live.length) = some 1 ∧
    (run timing env [alloc 0 1 0, measure 0 5, release 0 1 8] (initial [])).map
      (fun L ↦ L.live.length) = some 0 := by decide

/-- Measured space cannot be released while the measurement is still in progress. -/
theorem measurement_end_is_enforced :
    run timing env [alloc 0 1 0, measure 0 5, release 0 1 7] (initial []) = none := by decide

/-- A factory's workspace is live alongside its output, and its explicit release enables reuse. -/
theorem factory_workspace_is_counted_and_released :
    (run timing env [alloc 0 1 0, magic, release 1 4 18, alloc 5 4 18]
      (initial [])).map Ledger.peak = some 5 ∧
    (run timing env [alloc 0 1 0, magic, alloc 5 4 18]
      (initial [])).map Ledger.peak = some 9 := by decide

/-- Both the magic output and the factory workspace remain busy until delivery. -/
theorem factory_cannot_release_or_use_early :
    run timing env [alloc 0 1 0, magic, release 1 4 17] (initial []) = none ∧
      run timing env [alloc 0 1 0, magic, gate 0 17] (initial []) = none := by decide

/-- Equal-time disjoint operations are accepted; two users of one site are refused. -/
theorem concurrency_checks_identities :
    (run timing env [alloc 0 1 0, alloc 1 1 0, gate 0 5, gate 1 5]
      (initial [])).map Ledger.peak = some 2 ∧
      run timing env [alloc 0 1 0, gate 0 5, gate 0 5] (initial []) = none := by decide

/-- Space drops after release even when later allocations have distinct virtual addresses. -/
theorem fresh_virtual_addresses_reuse_physical_budget :
    (run timing env [alloc 0 2 0, release 0 2 5, alloc 2 3 5]
      (initial [])).map Ledger.peak = some 3 := by decide

#verify_clean use_without_allocation_refused
#verify_clean allocation_latency_is_enforced
#verify_clean wrong_release_refused
#verify_clean double_release_refused
#verify_clean false_release_count_refused
#verify_clean measurement_preserves_ownership
#verify_clean measurement_end_is_enforced
#verify_clean factory_workspace_is_counted_and_released
#verify_clean factory_cannot_release_or_use_early
#verify_clean concurrency_checks_identities
#verify_clean fresh_virtual_addresses_reuse_physical_budget

end FormalRV.QParamSpecSys.Lifetimes.Tests
