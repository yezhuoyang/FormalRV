import FormalRV.QParamSpecSys.Machine.StreamingDecode

/-! Exact work totals for variable-size decoding batches, including the partial final batch.
The proof telescopes scalar counts and never constructs a measurement or instruction trace. -/
namespace FormalRV.QParamSpecSys.StreamingBatchTotals
open DecodeBatching
set_option autoImplicit false

theorem prefix_step (rounds capacity index : Nat) :
    min rounds (index * capacity) + size rounds capacity index =
      min rounds ((index + 1) * capacity) := by
  unfold size
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem prefix_total (rounds capacity count : Nat) :
    ((List.range count).map (size rounds capacity)).sum = min rounds (count * capacity) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
      prefix_step rounds capacity count

theorem covered (rounds capacity : Nat) (positive : 0 < capacity) :
    rounds ≤ jobs rounds capacity * capacity := by
  by_cases empty : rounds = 0
  · subst rounds; exact Nat.zero_le _
  · have last := StreamingDecode.last_size rounds capacity positive (by omega)
    have bound := Nat.min_le_left capacity (rounds - (jobs rounds capacity - 1) * capacity)
    have count : 0 < jobs rounds capacity := by simp [jobs, empty]
    change size rounds capacity (jobs rounds capacity - 1) ≤ capacity at bound
    have identity : jobs rounds capacity - 1 + 1 = jobs rounds capacity := by omega
    have product := congrArg (fun value ↦ value * capacity) identity
    dsimp only at product
    rw [Nat.add_mul, Nat.one_mul] at product
    omega

theorem total (rounds capacity : Nat) (positive : 0 < capacity) :
    ((List.range (jobs rounds capacity)).map (size rounds capacity)).sum = rounds := by
  rw [prefix_total, min_eq_left (covered rounds capacity positive)]

#verify_clean prefix_step
#verify_clean prefix_total
#verify_clean covered
#verify_clean total
end FormalRV.QParamSpecSys.StreamingBatchTotals
