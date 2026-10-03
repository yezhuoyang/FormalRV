import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRunB

/-!
The accumulator word the fourth loop leaves: the input word plus the prime's window
contributions, with no reduction — every contribution is below `Mtrunc(modN, shT)` and the input word
leaves room for all of them.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators
open HoareLoop4LoopLabels (accumulator)
open HoareContributionValues (windowContribution)

/-- the prime's window contributions at a residue -/
def accSum (TB : Tables) (v : String → Nat) (r n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, windowContribution TB (v "P") (v "modN") (v "shT") (v "w4") (v "i") j
    (r / 2 ^ (j * v "w4") % 2 ^ v "w4")

theorem accSum_le (TB : Tables) (v : String → Nat) (r : Nat) :
    ∀ n, accSum TB v r n ≤ n * (v "modN" / 2 ^ v "shT" - 1)
  | 0 => by simp [accSum]
  | n + 1 => by
    have ih := accSum_le TB v r n
    have hw := HoareContributionValues.windowContribution_le TB (v "P") (v "modN") (v "shT")
      (v "w4") (v "i") n (r / 2 ^ (n * v "w4") % 2 ^ v "w4")
    unfold accSum at ih ⊢
    rw [Finset.sum_range_succ]
    rw [Nat.succ_mul]
    omega

/-- ★ the fourth loop's accumulator is the input word plus the contributions -/
theorem A4_value (TB : Tables) (v : String → Nat) (r a : Nat)
    (ha : a + v "W4" * (v "modN" / 2 ^ v "shT" - 1) < v "trunc") :
    A4 TB v r a = a + accSum TB v r (v "W4") := by
  have key : ∀ n, n ≤ v "W4" → accumulator TB (w4v v) (0, r, a) n = a + accSum TB v r n := by
    intro n
    induction n with
    | zero => intro _; simp [accumulator, accSum]
    | succ n ih =>
      intro hn
      have hs := accSum_le TB v r (n + 1)
      have hm : (n + 1) * (v "modN" / 2 ^ v "shT" - 1) ≤ v "W4" * (v "modN" / 2 ^ v "shT" - 1) :=
        Nat.mul_le_mul_right _ hn
      show (accumulator TB (w4v v) (0, r, a) n + _) % _ = _
      rw [ih (by omega)]
      show (a + accSum TB v r n + windowContribution TB (v "P") (v "modN") (v "shT") (v "w4")
        (v "i") n (r / 2 ^ (n * v "w4") % 2 ^ v "w4")) % v "trunc" = _
      rw [Nat.mod_eq_of_lt (by unfold accSum at hs ⊢; rw [Finset.sum_range_succ] at hs; omega)]
      unfold accSum
      rw [Finset.sum_range_succ]
      omega
  exact key (v "W4") le_rfl

#verify_clean A4_value

end FormalRV.Audit.Gidney2025.OnePrimeFramed
