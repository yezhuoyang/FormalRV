import FormalRV.Descent.Passes.Noise.LocatedStochastic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Evaluating a stochastic success bound: rate caps, the budget and `exp(−Λ)·s`

`fault_event_ge` (`LocatedStochastic`) bounds a faulty run's success probability by `exp(−Λ)·s`,
`Λ` a bound on the budget `Σ q/(1 − q)` of the run's locations and `s` the noiseless bound.  A paper
audit evaluates it at its published rates from a few classes of locations, each a count and a rate:
* `capsOf`: the rate caps of the classes, `n` copies of the rate `r` for each class `(n, r)`;
  `capsOf_mem`: every cap lies in `[0, 1)` when every rate does; `capsOf_budget`: the caps'
  budget is `Σ n · r/(1 − r)` over the classes, a sum `norm_num` evaluates;
* `exp_le_of_taylor`: `exp x ≤ y` for `0 ≤ x ≤ 1` from the degree-9 Taylor sum and its remainder;
  `exp_nat_add_le`: `exp (n + x) ≤ 2.7182818286ⁿ · y` from `exp x ≤ y`;
* `le_exp_neg_mul_of_exp_le`: `v ≤ exp(−Λ)·s` from `exp Λ ≤ e` and `v·e ≤ s₀ ≤ s`.

The instances are the `StochasticSuccess` modules of the paper audits
(`Audit/<paper>/Semantic/Compilation/StochasticSuccess.lean`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

/-- The rate caps of classes of locations: each pair `(n, r)` is `n` locations of rate `r`. -/
def capsOf : List (ℕ × ℝ) → List ℝ
  | [] => []
  | (n, r) :: cls => List.replicate n r ++ capsOf cls

/-- Every cap lies in `[0, 1)` when every class's rate does. -/
theorem capsOf_mem {cls : List (ℕ × ℝ)} (h : ∀ p ∈ cls, 0 ≤ p.2 ∧ p.2 < 1) :
    ∀ c ∈ capsOf cls, 0 ≤ c ∧ c < 1 := by
  induction cls with
  | nil => simp [capsOf]
  | cons p cls ih =>
    obtain ⟨n, r⟩ := p
    intro c hc
    simp only [capsOf, List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨-, rfl⟩ | hc
    · exact h _ List.mem_cons_self
    · exact ih (fun p hp ↦ h p (List.mem_cons_of_mem _ hp)) c hc

/-- The budget `Σ q/(1 − q)` of the caps is `Σ n · r/(1 − r)` over the classes `(n, r)`. -/
theorem capsOf_budget (cls : List (ℕ × ℝ)) :
    ((capsOf cls).map (fun q ↦ q / (1 - q))).sum =
      (cls.map (fun p ↦ (p.1 : ℝ) * (p.2 / (1 - p.2)))).sum := by
  induction cls with
  | nil => simp [capsOf]
  | cons p cls ih =>
    obtain ⟨n, r⟩ := p
    rw [capsOf, List.map_append, List.sum_append, budget_replicate, ih, List.map_cons,
      List.sum_cons]

/-- `exp x` for `0 ≤ x ≤ 1` is at most its Taylor sum to degree 9 plus the remainder bound. -/
theorem exp_le_of_taylor {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : ∑ i ∈ Finset.range 10, x ^ i / (Nat.factorial i : ℝ) +
      x ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℝ))) ≤ y) :
    Real.exp x ≤ y := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 10) (by norm_num)
  rw [abs_of_nonneg hx0] at hb
  have hb2 := (abs_le.mp hb).2
  push_cast at hb2 h ⊢
  linarith

/-- `exp z ≤ 2.7182818286ⁿ · y` for `z = n + x` and `exp x ≤ y`; `Real.exp_one_lt_d9` bounds `e`. -/
theorem exp_nat_add_le {n : ℕ} {x y z : ℝ} (hz : (n : ℝ) + x = z) (h : Real.exp x ≤ y) :
    Real.exp z ≤ 2.7182818286 ^ n * y := by
  subst hz
  rw [Real.exp_add, show Real.exp (n : ℝ) = Real.exp 1 ^ n by rw [← Real.exp_natCast_mul, mul_one]]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n) h
    (Real.exp_pos _).le (by positivity)

/-- A run's success bound: from `exp Λ ≤ e`, `0 ≤ v` and `v · e ≤ s₀`, `v ≤ exp(−Λ) · s` for every
noiseless bound `s ≥ s₀`. -/
theorem le_exp_neg_mul_of_exp_le {Λ e v s₀ s : ℝ} (he : Real.exp Λ ≤ e) (hv0 : 0 ≤ v)
    (hv : v * e ≤ s₀) (hs : s₀ ≤ s) : v ≤ Real.exp (-Λ) * s := by
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  calc v * Real.exp Λ ≤ v * e := mul_le_mul_of_nonneg_left he hv0
    _ ≤ s₀ := hv
    _ ≤ s := hs

#verify_clean capsOf_mem
#verify_clean capsOf_budget
#verify_clean exp_le_of_taylor
#verify_clean exp_nat_add_le
#verify_clean le_exp_neg_mul_of_exp_le

end FormalRV.Descent.Passes
