import FormalRV.Compile.Lowering.Records.LoopRecordSummary

/-!
# Latest-writer selection in iteration-major order

This module proves latest-writer selection in iteration-major order: earlier body positions have priority
within one iteration, while later iterations have priority over every earlier body position (`absent_rows`,
`site`, `iteration`). The lemmas deliberately permit older writes to the same key.
-/

namespace FormalRV.Compile.LoopLatestWriter

open FormalRV.QParamPPM (CReg)
open RecordLedger (Write latest)

theorem absent_rows (reg : CReg) (index : Nat) (indices : List Nat) (rows : Nat → List Write)
    (absent : ∀ i ∈ indices, latest reg index (rows i) = none) :
    latest reg index (indices.flatMap rows) = none := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
      rw [List.flatMap_cons, RecordLedger.latest_append, absent i (by simp)]
      exact ih (fun j member ↦ absent j (by simp [member]))

theorem site (reg : CReg) (index count chosen : Nat) (rows : Nat → List Write)
    (inside : chosen < count) (pair : TargetExecution.Pair)
    (hit : latest reg index (rows chosen) = some pair)
    (newer : ∀ s < chosen, latest reg index (rows s) = none) :
    latest reg index ((List.range count).flatMap rows) = some pair := by
  induction count with
  | zero => omega
  | succ count ih =>
      rw [List.range_succ, List.flatMap_append, RecordLedger.latest_append]
      by_cases earlier : chosen < count
      · rw [ih earlier]
        rfl
      · have last : chosen = count := by omega
        subst chosen
        have empty := absent_rows reg index (List.range count) rows
          (fun s member ↦ newer s (List.mem_range.mp member))
        simp [empty, hit]

theorem iteration (reg : CReg) (index count chosen : Nat) (rows : Nat → List Write)
    (inside : chosen < count) (pair : TargetExecution.Pair)
    (hit : latest reg index (rows chosen) = some pair)
    (newer : ∀ i < count, chosen < i → latest reg index (rows i) = none) :
    latest reg index ((List.range count).reverse.flatMap rows) = some pair := by
  induction count with
  | zero => omega
  | succ count ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, RecordLedger.latest_append]
      by_cases last : chosen = count
      · rw [← last, hit]
        rfl
      · have earlier : chosen < count := by omega
        rw [newer count (by omega) earlier]
        exact ih earlier (fun i inside ↦ newer i (by omega))

#verify_clean absent_rows
#verify_clean site
#verify_clean iteration

end FormalRV.Compile.LoopLatestWriter
