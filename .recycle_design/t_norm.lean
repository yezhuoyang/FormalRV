import Mathlib.Tactic
theorem tst : 1 * 2 ≠ 6 ∧ 1 * 2 ≠ 6 + (4 - 3) + (6 + 3 - 1) / 3 := by norm_num
