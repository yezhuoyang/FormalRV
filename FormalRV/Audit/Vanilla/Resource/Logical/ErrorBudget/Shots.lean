/-
  FormalRV.Audit.Vanilla.ErrorBudget.Shots

  The number of shots of textbook Shor at a modulus of at most 2048 bits, from the row of the
  logical-measurement stage (`Vanilla.qppm`, `spec program`):

      Pr[the order is found]  ≥  4 / (π² · invFact N)  −  E  −  L,

  `E` the approximation error of the rotations, `L = pL·N_L + pT·N_T + pI·N_I` the logical error.

  * `ideal_success_ge`: below `2^2048` the first term is at least `4/(300 π²)`, more than
    `1.3509·10⁻³` (`four_div_300_pi_sq_gt`).
  * `success_ge_of_row`: a run whose success meets the row, with `E ≤ 2.44·10⁻⁴` and logical error
    `L`, succeeds with probability more than `1.1069·10⁻³ − L`.
  * `expected_shots_le_of_row`: with no logical error (`L = 0`) the expected number of shots is at
    most `904`; `expected_shots_le_rsa2048` is the same with `E` the row's own approximation error
    at `m = 4096`, bounded in `ApproxError.rowApproxError_rsa2048_le`.
  * `idle_term_at_paper_rate`: the idle term of the validated listing at the paper's rate for
    distance 27 exceeds `5152`, so at that rate the row's right side is negative
    (`row_negative_at_paper_rate`).

  What is NOT proved here.  The count of idle block-rounds is the resource VM's
  (`Resource/Reports/RegisterTiles_q30M.vm.json`, `location.block_rounds`); it enters as the
  literal `idleBlockRounds`.  The theorems here are arithmetic on the row and take it as the
  hypothesis `hrow`.  That the compiled program under located noise meets the row is
  `artifact_meets_printed_spec` (`Semantic/Compilation/ArtifactMeetsPrintedSpec.lean`), and
  `success_probability_value` there has the form of `hrow` for one run: success at least
  `4 / (π²·invFact N) − E − L`.  It does not discharge `hrow` here: its `E` is the printed sum over
  the context's `synthEps` table, proved to be at least `rowApproxError m` and equal to it only if
  the table holds exactly the certified errors (not a Lean statement); its `L` is zero only at
  zero rates; and no theorem instantiates it at a 2048-bit modulus.
-/

import FormalRV.Shor.OrderFinding.TotientFactorialBound
import FormalRV.Shor.OrderFinding.RepeatedRuns
import FormalRV.Audit.Vanilla.Resource.Logical.ErrorBudget.ApproxError
import Mathlib.Analysis.Real.Pi.Bounds

namespace FormalRV.Audit.Vanilla.ErrorBudget

open FormalRV.SQIRPort (invFact invFact_pos invFact_le_of_lt_factorial two_pow_2048_le_factorial_301)

/-- ★ **The ideal circuit at a modulus below `2^2048`**: the row's first term is at least
`4/(300 π²)`. -/
theorem ideal_success_ge (N : ℕ) (hN : 0 < N) (h : N < 2 ^ 2048) :
    4 / (300 * Real.pi ^ 2) ≤ 4 / (Real.pi ^ 2 * (invFact N : ℝ)) := by
  have hK : invFact N ≤ 300 :=
    invFact_le_of_lt_factorial N 300 (lt_of_lt_of_le h two_pow_2048_le_factorial_301)
  have hKpos : (0 : ℝ) < (invFact N : ℝ) := by exact_mod_cast invFact_pos N hN
  have hKle : (invFact N : ℝ) ≤ 300 := by exact_mod_cast hK
  have hpi : (0 : ℝ) < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hpi hKpos)
  calc Real.pi ^ 2 * (invFact N : ℝ) ≤ Real.pi ^ 2 * 300 := mul_le_mul_of_nonneg_left hKle hpi.le
    _ = 300 * Real.pi ^ 2 := mul_comm _ _

/-- `4/(300 π²) > 1.3509·10⁻³`. -/
theorem four_div_300_pi_sq_gt : (13509 : ℝ) / 10000000 < 4 / (300 * Real.pi ^ 2) := by
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.141593 ^ 2 := pow_lt_pow_left₀ hpi hpos.le (by norm_num)
  have hsq' : Real.pi ^ 2 < 98696067 / 10000000 := lt_trans hsq (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Arithmetic of the row: an ideal success above `1.3509·10⁻³` and an approximation error of at
most `2.44·10⁻⁴` leave more than `1.1069·10⁻³ − L`. -/
theorem success_gt_of_ideal (ideal pr E L : ℝ) (hideal : (13509 : ℝ) / 10000000 < ideal)
    (hrow : ideal - E - L ≤ pr) (hE : E ≤ 244 / 1000000) :
    (11069 : ℝ) / 10000000 - L < pr := by
  linarith

/-- ★★ **One run at the point.**  A run whose success `pr` meets the row, with approximation error
at most `2.44·10⁻⁴`, succeeds with probability more than `1.1069·10⁻³ − L`. -/
theorem success_ge_of_row (N : ℕ) (hN : 0 < N) (h : N < 2 ^ 2048) (pr E L : ℝ)
    (hrow : 4 / (Real.pi ^ 2 * (invFact N : ℝ)) - E - L ≤ pr)
    (hE : E ≤ 244 / 1000000) :
    (11069 : ℝ) / 10000000 - L < pr :=
  success_gt_of_ideal _ pr E L
    (lt_of_lt_of_le four_div_300_pi_sq_gt (ideal_success_ge N hN h)) hrow hE

/-- A run that succeeds with probability more than `x` fails with probability at most `1 - x`. -/
theorem fail_le_of_success (x fi : ℝ) (h : x - 0 < 1 - fi) : fi ≤ 1 - x := by
  linarith

/-- ★★★ **The number of shots without logical error.**  If every run meets the row with
approximation error at most `2.44·10⁻⁴` and no logical error, then `k` runs all fail with
probability at most `(1 - p)^k` for `p = 1.1069·10⁻³`, and the expected number of shots is at
most `904`.  `f i` is the probability that run `i` fails given that the earlier runs failed. -/
theorem expected_shots_le_of_row (N : ℕ) (hN : 0 < N) (h : N < 2 ^ 2048) (E : ℝ)
    (hE : E ≤ 244 / 1000000) (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hrow : ∀ i, 4 / (Real.pi ^ 2 * (invFact N : ℝ)) - E - 0 ≤ 1 - f i) :
    Summable (fun k => ∏ i ∈ Finset.range k, f i) ∧
      ∑' k, ∏ i ∈ Finset.range k, f i ≤ 904 := by
  have hf : ∀ i, f i ≤ 1 - (11069 : ℝ) / 10000000 := fun i =>
    fail_le_of_success _ _ (success_ge_of_row N hN h (1 - f i) E 0 (hrow i) hE)
  obtain ⟨hs, hle⟩ := FormalRV.Shor.RepeatedRuns.expected_shots_le
    (p := (11069 : ℝ) / 10000000) (by norm_num) (by norm_num) f hf0 hf
  refine ⟨hs, le_trans hle ?_⟩
  norm_num

/-- ★★★★ **At the RSA-2048 point, with the row's own approximation error.**  `m = 4096` exponent
qubits, a modulus below `2^2048`, no logical error: the expected number of shots is at most
`904`.  The approximation error is no hypothesis here: it is `rowApproxError 4096`, bounded by
`rowApproxError_rsa2048_le`. -/
theorem expected_shots_le_rsa2048 (N : ℕ) (hN : 0 < N) (h : N < 2 ^ 2048) (f : ℕ → ℝ)
    (hf0 : ∀ i, 0 ≤ f i)
    (hrow : ∀ i, 4 / (Real.pi ^ 2 * (invFact N : ℝ)) - rowApproxError 4096 - 0 ≤ 1 - f i) :
    Summable (fun k => ∏ i ∈ Finset.range k, f i) ∧
      ∑' k, ∏ i ∈ Finset.range k, f i ≤ 904 :=
  expected_shots_le_of_row N hN h (rowApproxError 4096) rowApproxError_rsa2048_le f hf0 hrow

/-- The idle block-rounds of the validated listing `Vanilla.sysprog` on the register-tiles machine:
`location.block_rounds` of the resource VM's verdict
(`Resource/Reports/RegisterTiles_q30M.vm.json`). -/
def idleBlockRounds : ℕ := 5152793654127003754

/-- The paper's error law at distance 27 and physical error `10⁻³`:
`0.1·(100·10⁻³)^((27+1)/2) = 10⁻¹⁵` per logical qubit per round. -/
noncomputable def paperIdleRate : ℝ := 1 / 10 * (100 * (1 / 1000)) ^ ((27 + 1) / 2 : ℕ)

theorem paperIdleRate_eq : paperIdleRate = 1 / 10 ^ 15 := by
  unfold paperIdleRate
  norm_num

/-- ★ The idle term of the row at the paper's rate: more than `5152` expected logical failures. -/
theorem idle_term_at_paper_rate : (5152 : ℝ) < paperIdleRate * (idleBlockRounds : ℝ) := by
  rw [paperIdleRate_eq]
  unfold idleBlockRounds
  norm_num

/-- ★★ **At the paper's distance and rate the row proves nothing**: its right side is negative
whatever the approximation error and the other two logical terms are (all non-negative). -/
theorem row_negative_at_paper_rate (N : ℕ) (hN : 0 < N) (E Lother : ℝ) (hE : 0 ≤ E)
    (hL : 0 ≤ Lother) :
    4 / (Real.pi ^ 2 * (invFact N : ℝ)) - E
        - (Lother + paperIdleRate * (idleBlockRounds : ℝ)) < 0 := by
  have hidle := idle_term_at_paper_rate
  have hKpos : (1 : ℝ) ≤ (invFact N : ℝ) := by exact_mod_cast invFact_pos N hN
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [hpi]
  have hmul : Real.pi ^ 2 * 1 ≤ Real.pi ^ 2 * (invFact N : ℝ) :=
    mul_le_mul_of_nonneg_left hKpos (by positivity)
  have hden : (0 : ℝ) < Real.pi ^ 2 * (invFact N : ℝ) := by linarith
  have hbound : 4 / (Real.pi ^ 2 * (invFact N : ℝ)) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  linarith

end FormalRV.Audit.Vanilla.ErrorBudget
