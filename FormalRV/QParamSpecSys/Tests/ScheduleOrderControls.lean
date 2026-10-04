import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
Concrete counterexamples to commuting lifetime transitions merely because their qubits differ.
The existing ledger checks chronological starts and retains the maximum live allocation count.
Disjoint gates can therefore fail when inverted, and equal-time release/allocation ordering can
change the peak even when the final live leases and clock agree.

These small controls motivate an explicit indexed scheduling witness. They neither admit a
multi-parent compiler example nor prove quantum equivalence of reordered instructions. All
execution results below use the unchanged Lifetimes.run; there is no second resource fold.
-/

namespace FormalRV.QParamSpecSys.ScheduleOrderControls

open FormalRV.System.SysProg
open Lifetimes

def timing : SysParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
def env : String → Nat := fun _ ↦ 0

def earlier : SysOp := {
  kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 1, .ns⟩ }

def later : SysOp := {
  kind := .gate1q 0, qubits := [Site.dataAt (.lit 1)], startAt := ⟨.lit 3, .ns⟩ }

def dataOwned : Ledger := initial [(.data, 0), (.data, 1)]

/-- Both operations are individually valid and use distinct ready data sites at unequal times. -/
theorem unequal_start_isolation :
    usedKeys env earlier = [(.data, 0)] ∧ usedKeys env later = [(.data, 1)] ∧
    (usedKeys env earlier).Disjoint (usedKeys env later) ∧
    Time.toNs env earlier.startAt = 1 ∧ Time.toNs env later.startAt = 3 ∧
    validStep timing env dataOwned earlier = true ∧
    validStep timing env dataOwned later = true := by
  unfold List.Disjoint
  decide +kernel

theorem chronological_order_accepted :
    run timing env [earlier, later] dataOwned =
      some ⟨[⟨(.data, 0), 2⟩, ⟨(.data, 1), 4⟩], 2, 3⟩ := by decide +kernel

theorem inverted_order_refused : run timing env [later, earlier] dataOwned = none := by
  decide +kernel

/-- After the later gate the earlier gate's own qubit is still ready; the clock forbids it. -/
theorem inversion_retains_local_readiness :
    available (advance timing env dataOwned later) 1 (.data, 0) = true ∧
    shapeOK env earlier = true ∧
    (advance timing env dataOwned later).lastStart = 3 ∧
    ¬((advance timing env dataOwned later).lastStart ≤ Time.toNs env earlier.startAt) := by
  decide +kernel

def releaseA : SysOp := {
  kind := .releaseAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)]
  startAt := ⟨.lit 1, .ns⟩ }

def allocateB : SysOp := {
  kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 1)]
  startAt := ⟨.lit 1, .ns⟩ }

def aOwned : Ledger := initial [(.anc, 0)]

/-- The events have the same timestamp, disjoint identities and individually valid preconditions. -/
theorem equal_time_isolation :
    releasedKeys env releaseA = [(.anc, 0)] ∧ allocationKeys env allocateB = [(.anc, 1)] ∧
    (releasedKeys env releaseA).Disjoint (allocationKeys env allocateB) ∧
    Time.toNs env releaseA.startAt = 1 ∧ Time.toNs env allocateB.startAt = 1 ∧
    available aOwned 1 (.anc, 0) = true ∧
    validStep timing env aOwned releaseA = true ∧
    validStep timing env aOwned allocateB = true := by
  unfold List.Disjoint
  decide +kernel

theorem release_first_peak_one :
    run timing env [releaseA, allocateB] aOwned = some ⟨[⟨(.anc, 1), 2⟩], 1, 1⟩ := by
  decide +kernel

theorem allocation_first_peak_two :
    run timing env [allocateB, releaseA] aOwned = some ⟨[⟨(.anc, 1), 2⟩], 2, 1⟩ := by
  decide +kernel

/-- The complete live leases and clock agree, but the retained peaks differ in the actual runs. -/
theorem equal_final_contents_different_peak :
    (run timing env [releaseA, allocateB] aOwned).map
        (fun ledger ↦ (ledger.live, ledger.lastStart)) =
      (run timing env [allocateB, releaseA] aOwned).map
        (fun ledger ↦ (ledger.live, ledger.lastStart)) ∧
    (run timing env [releaseA, allocateB] aOwned).map Ledger.peak = some 1 ∧
    (run timing env [allocateB, releaseA] aOwned).map Ledger.peak = some 2 := by decide +kernel

def allocateAZero : SysOp := {
  kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)]
  startAt := ⟨.lit 0, .ns⟩ }

def allocateBZero : SysOp := { allocateB with startAt := ⟨.lit 0, .ns⟩ }

def releaseB : SysOp := {
  kind := .releaseAncilla (.lit 1), qubits := [Site.ancAt (.lit 1)]
  startAt := ⟨.lit 1, .ns⟩ }

def scopeA : List SysOp := [allocateAZero, releaseA]
def scopeB : List SysOp := [allocateBZero, releaseB]
def interleaved : List SysOp := [allocateAZero, allocateBZero, releaseA, releaseB]

/-- Each independent scope is complete and returns its own sole ancilla after reset finishes. -/
theorem individual_scopes_accepted :
    run timing env scopeA (initial []) = some ⟨[], 1, 1⟩ ∧
    run timing env scopeB (initial []) = some ⟨[], 1, 1⟩ ∧
    (allocationKeys env allocateAZero).Disjoint (allocationKeys env allocateBZero) ∧
    allocationKeys env allocateAZero = releasedKeys env releaseA ∧
    allocationKeys env allocateBZero = releasedKeys env releaseB := by
  unfold List.Disjoint
  decide +kernel

theorem concatenated_scopes_refused :
    run timing env (scopeA ++ scopeB) (initial []) = none := by decide +kernel

theorem interleaved_scopes_accepted :
    run timing env interleaved (initial []) = some ⟨[], 2, 1⟩ := by decide +kernel

/-- This concrete reordering retains each original operation exactly once. -/
theorem same_operation_occurrences : (scopeA ++ scopeB).Perm interleaved :=
  List.Perm.cons allocateAZero (List.Perm.swap allocateBZero releaseA [releaseB])

/-- Each scope's projection retains its original allocation-before-release order. -/
theorem interleaving_preserves_scope_order :
    interleaved.filter (fun op ↦
      (allocationKeys env op ++ releasedKeys env op).contains (.anc, 0)) = scopeA ∧
    interleaved.filter (fun op ↦
      (allocationKeys env op ++ releasedKeys env op).contains (.anc, 1)) = scopeB := by
  constructor <;> rfl

#verify_clean unequal_start_isolation
#verify_clean chronological_order_accepted
#verify_clean inverted_order_refused
#verify_clean inversion_retains_local_readiness
#verify_clean equal_time_isolation
#verify_clean release_first_peak_one
#verify_clean allocation_first_peak_two
#verify_clean equal_final_contents_different_peak
#verify_clean individual_scopes_accepted
#verify_clean concatenated_scopes_refused
#verify_clean interleaved_scopes_accepted
#verify_clean same_operation_occurrences
#verify_clean interleaving_preserves_scope_order

end FormalRV.QParamSpecSys.ScheduleOrderControls
