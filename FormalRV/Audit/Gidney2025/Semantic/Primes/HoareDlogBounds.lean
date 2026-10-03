import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTelescoping

/-! The discrete-log range follows from the exponent bit width and table bounds.
Padding in a final window contributes zero, regardless of the window width. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareDlogBounds
open HoareDlogValues HoareDlogTelescoping HoareDlogTables

theorem weightedWindows_eq_bits (j w y : Nat) (table : Nat → Nat) :
    weightedWindows j w y table =
      ∑ k ∈ Finset.range (j * w), if y.testBit k then table k else 0 := by
  induction j with
  | zero => simp [weightedWindows]
  | succ j ih =>
    simp only [weightedWindows] at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b < w := Finset.mem_range.mp hb
    simp only [Nat.testBit_mod_two_pow, hb', decide_true, Bool.true_and,
      Nat.testBit_div_two_pow, Nat.add_comm b (j * w)]

theorem weightedWindows_eq_low_bits (j w y m : Nat) (table : Nat → Nat)
    (hm : m ≤ j * w) (hy : y < 2 ^ m) :
    weightedWindows j w y table =
      ∑ k ∈ Finset.range m, if y.testBit k then table k else 0 := by
  rw [weightedWindows_eq_bits]
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro k hk hkm
  have hmk : m ≤ k := by simpa only [Finset.mem_range, not_lt] using hkm
  have hkbit : y.testBit k = false := Nat.testBit_eq_false_of_lt
    (hy.trans_le (Nat.pow_le_pow_right (by omega) hmk))
  simp [hkbit]

/-- The range required by each prime iteration follows from the actual input
width and the instance's tables (each entry below `p - 1`, as the top `requires` states),
without a dlogAfter-bound hypothesis. -/
theorem current_sum_lt (T : Tables) (j w y m p mx my i d cl : Nat)
    (hm : m ≤ j * w) (hy : y < 2 ^ m) (hbudget : m < 2 ^ (d - cl))
    (hp1 : 1 < T.pr i) (hg : ∀ k < mx, T.dg (i * mx + k) < T.pr i - 1)
    (hh : ∀ k < my, T.dh (i * my + k) < T.pr i - 1) (hmm : m ≤ mx + my) :
    weightedWindows j w y (dAtN T p mx my i) < (T.pr i - 1) * 2 ^ (d - cl) := by
  rw [weightedWindows_eq_low_bits j w y m _ hm hy]
  calc
    (∑ k ∈ Finset.range m, if y.testBit k then dAtN T p mx my i k else 0)
        ≤ ∑ _k ∈ Finset.range m, (T.pr i - 1) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          split
          · exact Nat.le_of_lt (dAtN_lt T p mx my i k hp1 hg hh (by omega))
          · omega
    _ = m * (T.pr i - 1) := by simp
    _ < 2 ^ (d - cl) * (T.pr i - 1) := Nat.mul_lt_mul_of_pos_right hbudget (by omega)
    _ = (T.pr i - 1) * 2 ^ (d - cl) := Nat.mul_comm _ _

#verify_clean weightedWindows_eq_bits
#verify_clean weightedWindows_eq_low_bits
#verify_clean current_sum_lt
end FormalRV.Audit.Gidney2025.HoareDlogBounds
