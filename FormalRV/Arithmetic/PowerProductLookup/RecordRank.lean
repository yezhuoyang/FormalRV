import Mathlib.Data.Nat.Log
import FormalRV.Verifier.ProofGate

/-!
# Record ranks for nontrivial subset masks

The compact lookup allocates one record to each positive mask with at least two
set bits. The arithmetic rank is strictly increasing on those masks. The source
binding separately proves that its fixed-width expression computes this rank.
-/

set_option autoImplicit false

namespace FormalRV.Arithmetic.PowerProductLookup

/-- Zero-based record rank after omitting the empty mask and singleton masks. -/
def recordRank (n : Nat) : Nat := n - 2 - n.log2

/-- Logarithmic block-boundary subtraction is monotone. -/
theorem sub_log2_monotone : Monotone (fun n : Nat ↦ n - n.log2) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hmul : n + 1 + 1 ≤ 2 * (n + 1) := by omega
    have hlog : (n + 1 + 1).log2 ≤ (2 * (n + 1)).log2 := by
      simpa only [Nat.log2_eq_log_two] using! Nat.log_mono_right (b := 2) hmul
    rw [Nat.log2_two_mul (by omega)] at hlog
    omega

/-- The rank is strictly increasing on positive masks that are not powers of two. -/
theorem recordRank_strict {n m : Nat} (hn : 0 < n) (hmn : n < m)
    (hnp : 2 ^ n.log2 ≠ n) (hmp : 2 ^ m.log2 ≠ m) :
    recordRank n < recordRank m := by
  unfold recordRank
  have hpred : m - 1 ≠ 0 := by omega
  have hmlow := Nat.log2_self_le (n := m) (by omega)
  have hnhigh := Nat.lt_two_pow_self (n := n.log2)
  have hnlow := Nat.log2_self_le (n := n) (by omega)
  have hmhigh := Nat.lt_log2_self (n := m)
  have hpredlog : (m - 1).log2 = m.log2 := by
    rw [Nat.log2_eq_iff hpred]
    constructor <;> omega
  have hmono := sub_log2_monotone (show n ≤ m - 1 by omega)
  dsimp only at hmono
  rw [hpredlog] at hmono
  omega

#verify_clean sub_log2_monotone
#verify_clean recordRank_strict

end FormalRV.Arithmetic.PowerProductLookup
