import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTelescoping

/-!
# Range of the discrete-log sum

This module shows that the discrete-log range follows from the window count and the table bound: each of the
`W1` windows contributes one table entry below `p - 1`, and `W1 ≤ m < 2^(D - cl)`. `windows_le_bits` bounds
the window count by the exponent bits, and `current_sum_lt` gives the range each prime iteration requires,
without a `dlogAfter` bound hypothesis.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareDlogBounds
open HoareDlogValues HoareDlogTelescoping HoareDlogTables

/-- The windows cover the exponent without a spare window, so there are at most as many windows
as exponent bits. -/
theorem windows_le_bits (W1 w m : Nat) (hw : 0 < w) (hcover : W1 * w < m + w) : W1 ≤ m := by
  by_contra hc
  have h1 := Nat.mul_le_mul_right w (show m + 1 ≤ W1 by omega)
  have h2 := Nat.le_mul_of_pos_right m hw
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- The range required by each prime iteration follows from the window count and the instance's
table (each entry below `p - 1`, as the top `requires` states), without a dlogAfter-bound
hypothesis. -/
theorem current_sum_lt (T : Tables) (j w y p W1 i d cl : Nat)
    (hbudget : j < 2 ^ (d - cl)) (hp1 : 1 < T.pr i)
    (hd : ∀ k < j, ∀ a < 2 ^ w, T.dw ((i * W1 + k) * 2 ^ w + a) < T.pr i - 1) :
    weightedWindows j w y (dAtN T p W1 w i) < (T.pr i - 1) * 2 ^ (d - cl) := by
  calc
    weightedWindows j w y (dAtN T p W1 w i)
        ≤ ∑ _k ∈ Finset.range j, (T.pr i - 1) := by
          unfold weightedWindows
          apply Finset.sum_le_sum
          intro k hk
          exact Nat.le_of_lt (dAtN_lt T p W1 w i k _
            (hd k (Finset.mem_range.mp hk) _ (Nat.mod_lt _ (Nat.two_pow_pos w))))
    _ = j * (T.pr i - 1) := by simp
    _ < 2 ^ (d - cl) * (T.pr i - 1) := Nat.mul_lt_mul_of_pos_right hbudget (by omega)
    _ = (T.pr i - 1) * 2 ^ (d - cl) := Nat.mul_comm _ _

#verify_clean windows_le_bits
#verify_clean current_sum_lt
end FormalRV.Audit.Gidney2025.HoareDlogBounds
