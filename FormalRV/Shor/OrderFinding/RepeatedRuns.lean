import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# From the success probability of one run to the number of runs

One run of order finding returns the order with probability at least `p`, and every value that
passes the classical check `a^d ≡ 1` is a multiple of the order, so the smallest checked value is
the order once one run has succeeded. This module turns `p` into the two figures a resource estimate
needs: `all_fail_le` bounds the probability that `k` runs all fail by `(1 - p)^k`, at most
`exp (-(p·k))` by `one_sub_pow_le_exp`, and `expected_shots_le` bounds the expected number of runs
up to the first success by `1/p`. The model takes `f i` as the probability that run `i` fails given
that the earlier runs failed, so no independence between runs is assumed, only `f i ≤ 1 - p`.
-/

namespace FormalRV.Shor.RepeatedRuns

/-- **`k` runs all fail with probability at most `(1 - p)^k`.** -/
theorem all_fail_le {p : ℝ} (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ 1 - p) (k : ℕ) :
    ∏ i ∈ Finset.range k, f i ≤ (1 - p) ^ k := by
  calc ∏ i ∈ Finset.range k, f i
      ≤ ∏ _i ∈ Finset.range k, (1 - p) :=
        Finset.prod_le_prod₀ (fun i _ => hf0 i) (fun i _ => hf i)
    _ = (1 - p) ^ k := by simp

/-- `(1 - p)^k ≤ exp (-(p·k))`: `k ≥ ln(1/δ)/p` runs leave a failure probability of at most `δ`. -/
theorem one_sub_pow_le_exp (p : ℝ) (hp : p ≤ 1) (k : ℕ) :
    (1 - p) ^ k ≤ Real.exp (-(p * k)) := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ k ≤ Real.exp (-p) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = Real.exp (-(p * k)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- **The expected number of runs is at most `1/p`.**  The sum of the probabilities that the
first `k` runs all fail converges, and it is at most `1/p`. -/
theorem expected_shots_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (f : ℕ → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ 1 - p) :
    Summable (fun k => ∏ i ∈ Finset.range k, f i) ∧
      ∑' k, ∏ i ∈ Finset.range k, f i ≤ 1 / p := by
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  have hgeo : Summable (fun k : ℕ => (1 - p) ^ k) := summable_geometric_of_lt_one h0 h1
  have hnn : ∀ k, 0 ≤ ∏ i ∈ Finset.range k, f i :=
    fun k => Finset.prod_nonneg (fun i _ => hf0 i)
  have hle : ∀ k, ∏ i ∈ Finset.range k, f i ≤ (1 - p) ^ k := all_fail_le f hf0 hf
  have hsum : Summable (fun k => ∏ i ∈ Finset.range k, f i) :=
    Summable.of_nonneg_of_le hnn hle hgeo
  refine ⟨hsum, ?_⟩
  calc ∑' k, ∏ i ∈ Finset.range k, f i
      ≤ ∑' k : ℕ, (1 - p) ^ k := hasSum_le hle hsum.hasSum hgeo.hasSum
    _ = (1 - (1 - p))⁻¹ := tsum_geometric_of_lt_one h0 h1
    _ = 1 / p := by rw [sub_sub_cancel, one_div]

end FormalRV.Shor.RepeatedRuns
