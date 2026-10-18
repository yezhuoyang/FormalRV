import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import FormalRV.Verifier.ProofGate

/-!
# Jacinto, Gouzien and Sangouard 2026: the space formulas and the idle-error term

Exact arithmetic on the paper's stated formulas (arXiv:2504.08891v2):

* the compact-layout processor size of App. H, `N_phys = 2 N_data - 1 + 2d` with
  `N_data = (3d+2)((d+1) n_rows - 1) + (2d+1)(d+1) + d`, and the totals of `tab:resource`;
* the idle term of every logical CNOT and Toffoli (App. I, J): each of the `L` logical qubits fails
  with probability `x = 2 α (p/p_th)^((d+1)/2)` per round, `α = 0.05`, `p = 10⁻³`,
  `p_th = 7.43 × 10⁻³` (Eq. (1)), so all of them with probability `1 - (1 - x)^L`.

At `d = 35`, `x < 2⁻⁵⁴`: half the spacing of binary64 numbers just below 1, so `1 - x` rounds to
`1` and the author code's `1 - (1 - x)**L` evaluates to exactly `0`. The theorems below show the
term is in fact about `1.74 × 10⁻¹³` per round. They are statements about rationals; the rounding
claim rests on the binary64 format, which Lean does not model here.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.Audit.Jacinto2026.PaperModel

/-! ## Space (App. H, `tab:resource`) -/

/-- Physical qubits of one compute processor with `ny` rows at distance `d` (App. H). -/
def nPhysProc (ny d : Nat) : Nat :=
  2 * ((3 * d + 2) * ((d + 1) * ny - 1) + (2 * d + 1) * (d + 1) + d) - 1 + 2 * d

/-- The three published processor sizes. -/
theorem published_processor_sizes :
    nPhysProc 11 35 = 89781 ∧ nPhysProc 9 39 = 91917 ∧ nPhysProc 6 47 = 91389 := by
  decide

/-- The corrected optimum's processor (`d = 37`, ten rows). -/
theorem corrected_processor_size : nPhysProc 10 37 = 91501 := by decide

/-- A factory processor is the factory table's qubits plus the code-only routing extension
`2(d - d_X2)(3 d_X2 + d_Z2 + d_m2) + d + d/2`; twice that is an integer. Factory 1 at `d = 35`
(`d_X2 = 35`): `85436 + 0 + 35 + 17.5`. -/
theorem two_factory_processors_d35 : 2 * (85436 + 35) + 35 = 170977 := by decide

/-- `tab:resource`, `p_Bell ≤ 2 %`: `377` compute processors of 89,781 and two factory processors. -/
theorem published_total_pbell_low : 377 * nPhysProc 11 35 + 170977 = 34018414 := by decide

/-- Logical qubits `4n + 3 c_pad + w_e - 1` (caption of `fig:full_algo`) at `c_pad = 29`, and the
processor count `⌈L / (2 n_rows)⌉ + 2`. -/
theorem published_logical_and_processors :
    4 * 2048 + 3 * 29 + 5 - 1 = 8283 ∧ (8283 + 22 - 1) / 22 + 2 = 379 := by decide

/-! ## The idle term -/

/-- `p / p_th = 10⁻³ / 7.43 × 10⁻³ = 100/743`. -/
def ratio : ℚ := 100 / 743

/-- Per-qubit, per-round idle failure at distance `d` (odd): `2 · 0.05 · (p/p_th)^((d+1)/2)`. -/
def idle (d : Nat) : ℚ := 1 / 10 * ratio ^ ((d + 1) / 2)

/-- ★ At `d = 35` the per-qubit term is below `2⁻⁵⁴`, so `1 - x` is `1` in binary64. -/
theorem idle_d35_below_half_ulp : idle 35 < 1 / 2 ^ 54 := by
  unfold idle ratio; norm_num

/-- …and at `d = 33` it is above `2⁻⁵⁴`: the author code's term is wrong there by rounding
(about 30% low) but not zero. -/
theorem idle_d33_above_half_ulp : 1 / 2 ^ 54 < idle 33 := by
  unfold idle ratio; norm_num

/-- Bernoulli: `1 - (1 - x)^L ≤ L x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le (x : ℚ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (L : Nat) :
    1 - (1 - x) ^ L ≤ L * x := by
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ -x by linarith) L
  have e : (1 + -x) = 1 - x := by ring
  rw [e] at h
  linarith

/-- The second Bonferroni bound: `(1 - x)^L ≤ 1 - L x + L² x² / 2` for `0 ≤ x ≤ 1`. -/
theorem pow_le_bonferroni (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ L : Nat, (1 - x) ^ L ≤ 1 - (L : ℚ) * x + (L : ℚ) ^ 2 * x ^ 2 / 2 := by
  intro L
  induction L with
  | zero => simp
  | succ n ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have step : (1 - x) ^ (n + 1) ≤ (1 - (n : ℚ) * x + (n : ℚ) ^ 2 * x ^ 2 / 2) * (1 - x) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x
    have hcube : 0 ≤ (n : ℚ) ^ 2 * x ^ 3 := by positivity
    have hsq : 0 ≤ x ^ 2 := by positivity
    have key : (1 - (n : ℚ) * x + (n : ℚ) ^ 2 * x ^ 2 / 2) * (1 - x)
        = 1 - ((n : ℚ) + 1) * x + ((n : ℚ) + 1) ^ 2 * x ^ 2 / 2
          - ((n : ℚ) ^ 2 * x ^ 3 + x ^ 2) / 2 := by ring
    push_cast
    linarith

/-- The exact all-qubit term lies between the first two Bonferroni bounds:
`L x - L² x² / 2 ≤ 1 - (1 - x)^L ≤ L x` (for `0 ≤ x ≤ 1`). -/
theorem one_sub_pow_bounds (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (L : Nat) :
    (L : ℚ) * x - (L : ℚ) ^ 2 * x ^ 2 / 2 ≤ 1 - (1 - x) ^ L ∧ 1 - (1 - x) ^ L ≤ L * x := by
  have := pow_le_bonferroni x hx0 hx1 L
  exact ⟨by linarith, one_sub_pow_le x hx0 hx1 L⟩

/-- ★★ At the published distance 35 the idle term of the 8,283 logical qubits is at least
`1.7 × 10⁻¹³` per round, not `0`. -/
theorem idle_all_qubits_d35_positive :
    (17 : ℚ) / 10 ^ 14 < 1 - (1 - idle 35) ^ 8283 := by
  have hx0 : 0 ≤ idle 35 := by unfold idle ratio; norm_num
  have hx1 : idle 35 ≤ 1 := by unfold idle ratio; norm_num
  have h := (one_sub_pow_bounds (idle 35) hx0 hx1 8283).1
  have hv : (17 : ℚ) / 10 ^ 14 < (8283 : ℚ) * idle 35 - (8283 : ℚ) ^ 2 * idle 35 ^ 2 / 2 := by
    unfold idle ratio; norm_num
  generalize (1 - idle 35) ^ 8283 = Q at h ⊢
  push_cast at h
  linarith

/-- …and at most `1.75 × 10⁻¹³`. -/
theorem idle_all_qubits_d35_upper :
    1 - (1 - idle 35) ^ 8283 < (175 : ℚ) / 10 ^ 15 := by
  have hx0 : 0 ≤ idle 35 := by unfold idle ratio; norm_num
  have hx1 : idle 35 ≤ 1 := by unfold idle ratio; norm_num
  have h := (one_sub_pow_bounds (idle 35) hx0 hx1 8283).2
  have hv : (8283 : ℚ) * idle 35 < 175 / 10 ^ 15 := by unfold idle ratio; norm_num
  generalize (1 - idle 35) ^ 8283 = Q at h ⊢
  push_cast at h
  linarith

/-- Bell pairs per seam per round (`2 d`): 70 at the published distance, 74 at the corrected one. -/
theorem bell_pairs_per_round : 2 * 35 = 70 ∧ 2 * 37 = 74 := by decide

#verify_clean published_processor_sizes
#verify_clean corrected_processor_size
#verify_clean two_factory_processors_d35
#verify_clean published_total_pbell_low
#verify_clean published_logical_and_processors
#verify_clean idle_d35_below_half_ulp
#verify_clean idle_d33_above_half_ulp
#verify_clean one_sub_pow_le
#verify_clean pow_le_bonferroni
#verify_clean one_sub_pow_bounds
#verify_clean idle_all_qubits_d35_positive
#verify_clean idle_all_qubits_d35_upper
#verify_clean bell_pairs_per_round

end FormalRV.Audit.Jacinto2026.PaperModel
