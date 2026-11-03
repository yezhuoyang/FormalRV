import FormalRV.Shor.OrderFinding.RepeatedRuns
import Mathlib.Analysis.SpecificLimits.Normed
import FormalRV.Verifier.ProofGate

/-!
# Repeating runs until `k + 1` have succeeded

`RepeatedRuns.expected_shots_le` is the number of runs up to the first success. A multi-sample
post-processing needs several good samples. For independent runs of success probability `p`, the
`k + 1`-th success comes after exactly `j` failures with the negative binomial probability
`negBin k p j = C(j + k, k)·p^(k+1)·(1 - p)^j`. It sums to one (`negBin_hasSum`); its mean, in runs
`j + k + 1`, is `(k + 1)/p` (`negBin_mean`), and a lower bound `b` on `p` gives `(k + 1)/b`
(`negBin_mean_le`).
-/

set_option autoImplicit false

namespace FormalRV.Shor.RepeatedRuns

open scoped BigOperators

/-- The probability that the `k + 1`-th success of independent runs of success probability `p`
comes after exactly `j` failures. -/
noncomputable def negBin (k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ((j + k).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ j

private theorem norm_fail_lt {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : ‖(1 - p : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

/-- **The law sums to one**: some run brings the `k + 1`-th success, almost surely. -/
theorem negBin_hasSum (k : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : HasSum (negBin k p) 1 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k (norm_fail_lt hp hp1)).mul_left
    (p ^ (k + 1))
  have he : p ^ (k + 1) * (1 / (1 - (1 - p)) ^ (k + 1)) = 1 := by
    rw [sub_sub_cancel]
    field_simp
  rw [he] at h
  convert h using 2 with j
  unfold negBin
  ring

/-- **The mean number of runs up to the `k + 1`-th success is `(k + 1)/p`.** -/
theorem negBin_mean (k : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun j : ℕ ↦ ((j + k + 1 : ℕ) : ℝ) * negBin k p j) (((k : ℝ) + 1) / p) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (k + 1) (norm_fail_lt hp hp1)).mul_left
    (((k : ℝ) + 1) * p ^ (k + 1))
  have he : ((k : ℝ) + 1) * p ^ (k + 1) * (1 / (1 - (1 - p)) ^ (k + 1 + 1)) =
      ((k : ℝ) + 1) / p := by
    rw [sub_sub_cancel]
    field_simp
    ring
  rw [he] at h
  convert h using 2 with j
  unfold negBin
  have hc : ((j + k + 1 : ℕ) : ℝ) * ((j + k).choose k : ℝ) =
      ((k : ℝ) + 1) * ((j + (k + 1)).choose (k + 1) : ℝ) := by
    have := Nat.add_one_mul_choose_eq (j + k) k
    rw [show j + (k + 1) = j + k + 1 from rfl]
    exact_mod_cast (by rw [this]; ring : (j + k + 1) * (j + k).choose k =
      (k + 1) * (j + k + 1).choose (k + 1))
  calc ((j + k + 1 : ℕ) : ℝ) * (((j + k).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ j)
      = (((j + k + 1 : ℕ) : ℝ) * ((j + k).choose k : ℝ)) * p ^ (k + 1) * (1 - p) ^ j := by ring
    _ = _ := by rw [hc]; ring

/-- A lower bound on the success probability bounds the mean number of runs. -/
theorem negBin_mean_le (k : ℕ) {p b : ℝ} (hb : 0 < b) (hbp : b ≤ p) (hp1 : p ≤ 1) :
    ∑' j : ℕ, ((j + k + 1 : ℕ) : ℝ) * negBin k p j ≤ ((k : ℝ) + 1) / b := by
  have hp : 0 < p := hb.trans_le hbp
  rw [(negBin_mean k hp hp1).tsum_eq]
  exact div_le_div_of_nonneg_left (by positivity) hb hbp

#verify_clean negBin_hasSum
#verify_clean negBin_mean
#verify_clean negBin_mean_le

end FormalRV.Shor.RepeatedRuns
