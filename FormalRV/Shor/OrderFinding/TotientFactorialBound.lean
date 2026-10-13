/-
  FormalRV.SQIRPort.TotientFactorialBound

  A sharper totient lower bound than `phi_n_over_n_lowerbound_proved`, by the same elementary
  argument carried one step further:

      φ(r) / r  ≥  1 / invFact N        for 0 < r ≤ N,

  where `invFact N` is the largest `k` with `k! ≤ N` (written as a count, the form the
  specification row of `Shor.prog` prints).

  1. `primeFactors_totient_product_ge` (`TotientLowerBound`): `φ(r)/r ≥ 1/(ω + 1)`, `ω` the number
     of distinct prime factors of `r`.
  2. New here: the product of `ω` distinct numbers `≥ 2` is at least `(ω + 1)!`, because the
     largest of them is at least `ω + 1`.  The distinct prime factors of `r` divide `r`, so
     `(ω + 1)! ≤ r ≤ N`.
  3. Hence every `k ≤ ω + 1` has `k! ≤ N`, and `ω + 1 ≤ invFact N`.

  `phi_n_over_n_lowerbound_proved` stops at `ω ≤ log₂ r` and then weakens `1/(log₂ N + 1)` to
  `e⁻²/(log₂ N)⁴`.  At a 2048-bit `N` that is `7.7·10⁻¹⁵`; `1/(log₂ N + 1)` is `4.9·10⁻⁴`; and
  `invFact N = 300`, so the bound here is `1/300 = 3.3·10⁻³` (`invFact_le_of_lt_factorial`).
-/

import FormalRV.Shor.OrderFinding.TotientLowerBound
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

namespace FormalRV.SQIRPort

open Nat

/-- A finite set of naturals, each at least `2`, has product at least `(card + 1)!`: its largest
element is at least `card + 1`. -/
theorem factorial_card_succ_le_prod (s : Finset ℕ) :
    (∀ x ∈ s, 2 ≤ x) → (s.card + 1)! ≤ ∏ x ∈ s, x := by
  refine Finset.induction_on_max s ?_ ?_
  · intro _
    simp
  · intro a s hlt ih h
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ha : a ∉ s := fun hmem => lt_irrefl a (hlt a hmem)
    have hsub : s ⊆ Finset.Ico 2 a := fun x hx => Finset.mem_Ico.mpr ⟨hs x hx, hlt x hx⟩
    have hcard : s.card ≤ a - 2 := by
      have := Finset.card_le_card hsub
      simpa using this
    have ha2 : 2 ≤ a := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih hs)

/-- ★ `(ω(n) + 1)! ≤ n`: the distinct prime factors of `n` are at least `2` and their product
divides `n`. -/
theorem factorial_card_primeFactors_succ_le (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card + 1)! ≤ n :=
  le_trans
    (factorial_card_succ_le_prod n.primeFactors
      (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le))
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

/-- ★ **The inverse factorial**: the number of `k ≤ log₂ N` with `(k + 1)! ≤ N`.  For `N ≥ 1` it
is the largest `k` with `k! ≤ N` (`invFact_le_of_lt_factorial`, `le_invFact_of_factorial_le`); it is
written as this count because the specification row prints it so:
`Σ k < ilog2 N + 1 . (if (Π i < k + 1 . (i + 1)) ≤ N then 1 else 0)`. -/
def invFact (N : ℕ) : ℕ :=
  ((Finset.range (Nat.log 2 N + 1)).filter (fun k => (k + 1)! ≤ N)).card

/-- `invFact N ≤ K` whenever `N < (K + 1)!`. -/
theorem invFact_le_of_lt_factorial (N K : ℕ) (h : N < (K + 1)!) : invFact N ≤ K := by
  have hsub : (Finset.range (Nat.log 2 N + 1)).filter (fun k => (k + 1)! ≤ N)
      ⊆ Finset.range K := by
    intro k hk
    have hk' : (k + 1)! ≤ N := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_range]
    by_contra hge
    have : (K + 1)! ≤ (k + 1)! := Nat.factorial_le (by omega)
    omega
  have := Finset.card_le_card hsub
  simpa [invFact] using this

/-- `K ≤ invFact N` whenever `K! ≤ N`. -/
theorem le_invFact_of_factorial_le (N K : ℕ) (h : K ! ≤ N) : K ≤ invFact N := by
  have hsub : Finset.range K
      ⊆ (Finset.range (Nat.log 2 N + 1)).filter (fun k => (k + 1)! ≤ N) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hfac : (k + 1)! ≤ N := le_trans (Nat.factorial_le (by omega)) h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hfac⟩
    -- `2^k ≤ (k + 1)! ≤ N`, so `k ≤ log₂ N`
    have hpow : 2 ^ k ≤ (k + 1)! := by
      have h := @Nat.factorial_mul_pow_le_factorial 1 k
      rw [Nat.factorial_one, Nat.one_mul, Nat.add_comm 1 k] at h
      exact h
    have : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (le_trans hpow hfac)
    omega
  have := Finset.card_le_card hsub
  simpa [invFact] using this

/-- ★★ **The number of distinct prime factors of `r ≤ N`, plus one, is at most `invFact N`.** -/
theorem card_primeFactors_succ_le_invFact (r N : ℕ) (hr : 0 < r) (hrN : r ≤ N) :
    r.primeFactors.card + 1 ≤ invFact N :=
  le_invFact_of_factorial_le N _ (le_trans (factorial_card_primeFactors_succ_le r hr) hrN)

/-- The totient ratio is the product of `1 - 1/p` over the distinct prime factors.
`phi_n_over_n_lowerbound_proved` derives the same identity inside its proof; it is stated here
rather than factored out of `TotientLowerBound`, which the whole order-finding chain imports. -/
theorem totient_div_eq_prod_totFactor (r : ℕ) (hr : 0 < r) :
    (Nat.totient r : ℝ) / (r : ℝ) = ∏ p ∈ r.primeFactors, totFactor p := by
  have h_r_R_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h := Nat.totient_eq_mul_prod_factors r
  have hQ : ((r.totient : ℚ) : ℝ)
            = ((r : ℚ) * ∏ p ∈ r.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) := by
    exact_mod_cast h
  push_cast at hQ
  have hR : (r.totient : ℝ)
            = (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹) := hQ
  rw [hR]
  have h_factor_eq : ∀ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹ : ℝ) = totFactor p :=
    fun p _ => rfl
  rw [Finset.prod_congr rfl h_factor_eq]
  field_simp

/-- ★★★ **Euler's totient, the sharper elementary bound**: `φ(r)/r ≥ 1/invFact N` for
`0 < r ≤ N`. -/
theorem totient_div_ge_inv_invFact (r N : ℕ) (hr : 0 < r) (hrN : r ≤ N) :
    (1 : ℝ) / (invFact N : ℝ) ≤ (Nat.totient r : ℝ) / (r : ℝ) := by
  rw [totient_div_eq_prod_totFactor r hr]
  have h1 : (1 : ℝ) / ((r.primeFactors.card + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ r.primeFactors, totFactor p := primeFactors_totient_product_ge r
  have h2 : r.primeFactors.card + 1 ≤ invFact N := card_primeFactors_succ_le_invFact r N hr hrN
  have hpos : (0 : ℝ) < ((r.primeFactors.card + 1 : ℕ) : ℝ) := by positivity
  have h3 : (1 : ℝ) / (invFact N : ℝ) ≤ 1 / ((r.primeFactors.card + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hpos (by exact_mod_cast h2)
  exact le_trans h3 h1

/-- `invFact N` is positive for `N ≥ 1`. -/
theorem invFact_pos (N : ℕ) (hN : 0 < N) : 0 < invFact N :=
  le_invFact_of_factorial_le N 1 (by rw [Nat.factorial_one]; exact hN)

/-- `2^2048 ≤ 301!`: every `N` of at most 2048 bits has `invFact N ≤ 300`. -/
theorem two_pow_2048_le_factorial_301 : 2 ^ 2048 ≤ (301)! := by
  decide +kernel

/-- ★ At a modulus of at most 2048 bits the totient ratio of every `0 < r ≤ N` is at least
`1/300`. -/
theorem totient_div_ge_of_lt_two_pow_2048 (r N : ℕ) (hr : 0 < r) (hrN : r ≤ N)
    (hN : N < 2 ^ 2048) :
    (1 : ℝ) / 300 ≤ (Nat.totient r : ℝ) / (r : ℝ) := by
  have h1 := totient_div_ge_inv_invFact r N hr hrN
  have h2 : invFact N ≤ 300 :=
    invFact_le_of_lt_factorial N 300 (lt_of_lt_of_le hN two_pow_2048_le_factorial_301)
  have hpos : 0 < invFact N := invFact_pos N (lt_of_lt_of_le hr hrN)
  have hposR : (0 : ℝ) < (invFact N : ℝ) := by exact_mod_cast hpos
  have h3 : (1 : ℝ) / 300 ≤ 1 / (invFact N : ℝ) :=
    one_div_le_one_div_of_le hposR (by exact_mod_cast h2)
  exact le_trans h3 h1

end FormalRV.SQIRPort
