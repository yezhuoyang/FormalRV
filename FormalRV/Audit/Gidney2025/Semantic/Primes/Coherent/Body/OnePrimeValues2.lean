import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRunB

/-!
# The accumulator word after the fourth loop

This module computes the accumulator word the fourth loop leaves (`A4_value`): the input word plus the
prime's window contributions `accSum`, reduced modulo `trunc`, since the loop adds each contribution modulo
`trunc`.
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

/-- the fourth loop's accumulator is the input word plus the contributions, modulo `trunc` -/
theorem A4_value (TB : Tables) (v : String → Nat) (r a : Nat) (ha : a < v "trunc") :
    A4 TB v r a = (a + accSum TB v r (v "W4")) % v "trunc" := by
  have key : ∀ n, n ≤ v "W4" →
      accumulator TB (w4v v) (0, r, a) n = (a + accSum TB v r n) % v "trunc" := by
    intro n
    induction n with
    | zero => intro _; simp [accumulator, accSum, Nat.mod_eq_of_lt ha]
    | succ n ih =>
      intro hn
      show (accumulator TB (w4v v) (0, r, a) n + _) % _ = _
      rw [ih (by omega)]
      show ((a + accSum TB v r n) % v "trunc" + windowContribution TB (v "P") (v "modN")
        (v "shT") (v "w4") (v "i") n (r / 2 ^ (n * v "w4") % 2 ^ v "w4")) % v "trunc" = _
      rw [Nat.mod_add_mod]
      unfold accSum
      rw [Finset.sum_range_succ, Nat.add_assoc]
  exact key (v "W4") le_rfl

#verify_clean A4_value

end FormalRV.Audit.Gidney2025.OnePrimeFramed
