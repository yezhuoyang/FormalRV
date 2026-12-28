import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import FormalRV.Verifier.ProofGate

/-!
# IonQ 2026: the success probability the paper states

Exact arithmetic on the paper's own chain from its stated inputs (arXiv:2609.05625v1, "Single-shot
success probability" and Appendix "Logical failure probability").  Nothing here is about the
program or the device: every input is a figure the paper prints.

* `logical_failure`: the five failure probabilities the paper lists (memory `0.2327`, logical
  measurements `0.00378`, `CCZ` states `0.0371`, the readout `7.64·10⁻⁵`, the reservoir
  `7.32·10⁻⁴`) combine, as independent events, to `0.26455…`: the paper's `0.2646`, and the
  `26.45 %` of its main text is that figure truncated.
* `linear_budget`: the same five as a sum of rates over locations, `Λ = 0.30731…`
  (`N_SEC·p_SEC + N_meas·p_Vit + N_CCZ·p_CCZ + p_iQFT + p_res`), the form in which the audits state
  a logical error budget.  `n_sec`: the number of syndrome cycles the paper charges, `2.83615·10¹⁰`.
* `mosca_bound`: Mosca's bound `((r − 1)/r)·(8/π²)²` for the group order of secp256k1 lies between
  `0.65702` and `0.65703` (the paper: `≈ 0.657`).
* `oracle_bound`: with the appendix's bound `p_f ≤ 0.03346` on the approximate oracle's failure
  probability, `(√P − 2 p_f)²` is at least `0.553`, the figure the paper states.
  `oracle_bound_rounded`: with the main text's rounded `p_f ≤ 0.0335` it is below `0.553`
  (`0.5528…`): the printed `0.553` needs the unrounded bound.
* `end_to_end`: times the probability of no logical failure, `0.4067…`: the paper's `40.7 %`;
  `end_to_end_heuristic`: from the heuristic `0.99`, `0.6334…`: the paper's `63.3 %` (and its
  `0.861` before logical errors).
* `expected_runs`: at these per-run probabilities a run succeeds after at most `2.46` and `1.58`
  runs on average.

The bound `(max 0 (√P − 2 p_f))²` itself is proved in
`Semantic/Success/ApproximateOracle.expected_prob`, Mosca's bound for registers of any two widths
in `Shor/DiscreteLog/TwoRegister.dlog_good_outcome_prob_ge`, and the two together at the paper's
point in `Semantic/Success/PaperPoint.paper_oracle_success`: `0.553` is a theorem about approximate
oracles, and this module's `mosca_bound` and `oracle_bound` are its numbers.
-/

set_option autoImplicit false
-- this linter exceeds the recursion depth on the 256-bit group order
set_option linter.constructorNameAsVariable false

namespace FormalRV.Audit.IonQ.Resource.Logical

/-! ## Logical failure -/

/-- The five failure probabilities of the paper's "Logical failure probability". -/
def pMem : ℚ := 2327 / 10000
def pMeasure : ℚ := 378 / 100000
def pCcz : ℚ := 371 / 10000
def pIqft : ℚ := 764 / 10000000
def pReservoir : ℚ := 732 / 1000000

/-- The probability of a logical failure, the five taken as independent. -/
def pLogical : ℚ := 1 - (1 - pMem) * (1 - pMeasure) * (1 - pCcz) * (1 - pIqft) * (1 - pReservoir)

/-- **The paper's `0.2646`** (and its `26.45 %`, the same figure truncated). -/
theorem logical_failure : (26455 : ℚ) / 100000 < pLogical ∧ pLogical < 26456 / 100000 := by
  unfold pLogical pMem pMeasure pCcz pIqft pReservoir
  constructor <;> norm_num

/-- The number of syndrome cycles charged to memory: every layer on all 69 blocks, at the mean
duration `5.46218` of a `CCZ` injection. -/
def nSec : ℚ := 75251329 * (546218 / 100000) * 69

/-- **The paper's `N_SEC = 2.83615·10¹⁰`.** -/
theorem n_sec : (283615 : ℚ) * 10 ^ 5 ≤ nSec ∧ nSec < 283616 * 10 ^ 5 := by
  unfold nSec
  constructor <;> norm_num

/-- The paper's rates: a Q102 block per syndrome cycle, a Viterbi measurement of weight 30, a `CCZ`
state. -/
def rateSec : ℚ := 934 / 10 ^ 14
def rateVit : ℚ := 102 / 10 ^ 13
def rateCcz : ℚ := 936 / 10 ^ 12

/-- The same failures as a sum of rates over locations: the syndrome cycles, the 369,882,166
logical measurements outside Toffoli gates, the 40,420,330 `CCZ` states, the readout and the
reservoir. -/
def budget : ℚ := nSec * rateSec + 369882166 * rateVit + 40420330 * rateCcz + pIqft + pReservoir

/-- **The linear budget** is `0.30731…`: memory `0.2649`, measurements `0.0038`, `CCZ` states
`0.0378`. -/
theorem linear_budget :
    (30731 : ℚ) / 100000 < budget ∧ budget < 30732 / 100000 ∧
      (2648 : ℚ) / 10000 < nSec * rateSec ∧ nSec * rateSec < 2649 / 10000 ∧
      (40420330 : ℚ) * rateCcz < 379 / 10000 := by
  unfold budget nSec rateSec rateVit rateCcz pIqft pReservoir
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Success of the algorithm -/

/-- The order of the group of secp256k1. -/
def secpOrder : ℕ :=
  115792089237316195423570985008687907852837564279074904382605163141518161494337

/-- Mosca's bound for the ideal algorithm with power-of-two transforms, as the paper states it. -/
noncomputable def moscaBound : ℝ :=
  ((secpOrder : ℝ) - 1) / secpOrder * (8 / Real.pi ^ 2) ^ 2

/-- `(r − 1)/r` lies between `1 − 10⁻⁷⁰` and `1`. -/
theorem order_ratio :
    (1 : ℝ) - 1 / 10 ^ 70 < ((secpOrder : ℝ) - 1) / secpOrder ∧
      ((secpOrder : ℝ) - 1) / secpOrder < 1 := by
  have hr : (0 : ℝ) < secpOrder := by norm_num [secpOrder]
  constructor
  · rw [lt_div_iff₀ hr]
    norm_num [secpOrder]
  · rw [div_lt_one hr]
    linarith

/-- `8/π²` lies between `0.8105694` and `0.8105695`. -/
theorem eight_over_pi_sq :
    (8105694 : ℝ) / 10000000 < 8 / Real.pi ^ 2 ∧ 8 / Real.pi ^ 2 < 8105695 / 10000000 := by
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  have hpos : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem mosca_pos : 0 < moscaBound := by
  obtain ⟨hf1, _⟩ := order_ratio
  have hf0 : (0 : ℝ) < ((secpOrder : ℝ) - 1) / secpOrder := by
    have : (0 : ℝ) < 1 - 1 / 10 ^ 70 := by norm_num
    linarith
  have hq : (0 : ℝ) < (8 / Real.pi ^ 2) ^ 2 := by have := Real.pi_pos; positivity
  exact mul_pos hf0 hq

/-- The square root of Mosca's bound lies between `0.810569` and `0.810570`. -/
theorem sqrt_mosca :
    (810569 : ℝ) / 1000000 < Real.sqrt moscaBound ∧ Real.sqrt moscaBound < 810570 / 1000000 := by
  obtain ⟨hq1, hq2⟩ := eight_over_pi_sq
  obtain ⟨hf1, hf2⟩ := order_ratio
  have hq : (0 : ℝ) < 8 / Real.pi ^ 2 := by have := Real.pi_pos; positivity
  have hsq1 : ((8105694 : ℝ) / 10000000) ^ 2 < (8 / Real.pi ^ 2) ^ 2 :=
    pow_lt_pow_left₀ hq1 (by norm_num) (by norm_num)
  have hsq2 : (8 / Real.pi ^ 2) ^ 2 < ((8105695 : ℝ) / 10000000) ^ 2 :=
    pow_lt_pow_left₀ hq2 hq.le (by norm_num)
  have hsq0 : (0 : ℝ) < (8 / Real.pi ^ 2) ^ 2 := by positivity
  constructor
  · rw [show ((810569 : ℝ) / 1000000) = Real.sqrt ((810569 / 1000000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt (by positivity)
    unfold moscaBound
    nlinarith
  · rw [show ((810570 : ℝ) / 1000000) = Real.sqrt ((810570 / 1000000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt mosca_pos.le
    unfold moscaBound
    nlinarith

/-- **Mosca's bound, `≈ 0.657`.** -/
theorem mosca_bound : (65702 : ℝ) / 100000 < moscaBound ∧ moscaBound < 65703 / 100000 := by
  obtain ⟨h1, h2⟩ := sqrt_mosca
  have hs := Real.sq_sqrt mosca_pos.le
  have hn := Real.sqrt_nonneg moscaBound
  constructor <;> nlinarith

/-- The bound on the approximate oracle's failure probability: the appendix's `0.03346`, and the
main text's rounding of it. -/
noncomputable def pFail : ℝ := 3346 / 100000
noncomputable def pFailRounded : ℝ := 335 / 10000

/-- **The paper's `0.553`**: `(√P − 2 p_f)²` at Mosca's bound and `p_f ≤ 0.03346`. -/
theorem oracle_bound :
    (553 : ℝ) / 1000 ≤ (Real.sqrt moscaBound - 2 * pFail) ^ 2 ∧
      (Real.sqrt moscaBound - 2 * pFail) ^ 2 < 5531 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt_mosca
  unfold pFail
  constructor <;> nlinarith

/-- With the main text's rounded `p_f ≤ 0.0335` the same expression is below `0.553`. -/
theorem oracle_bound_rounded :
    (5528 : ℝ) / 10000 < (Real.sqrt moscaBound - 2 * pFailRounded) ^ 2 ∧
      (Real.sqrt moscaBound - 2 * pFailRounded) ^ 2 < 553 / 1000 := by
  obtain ⟨h1, h2⟩ := sqrt_mosca
  unfold pFailRounded
  constructor <;> nlinarith

/-- **The paper's `40.7 %`**: the bound of `oracle_bound` times the probability of no logical
failure. -/
theorem end_to_end :
    (4067 : ℝ) / 10000 < (Real.sqrt moscaBound - 2 * pFail) ^ 2 * (1 - (pLogical : ℝ)) ∧
      (Real.sqrt moscaBound - 2 * pFail) ^ 2 * (1 - (pLogical : ℝ)) < 4068 / 10000 := by
  obtain ⟨h1, h2⟩ := oracle_bound
  obtain ⟨l1, l2⟩ := logical_failure
  have l1' : ((26455 : ℚ) / 100000 : ℝ) < (pLogical : ℝ) := by exact_mod_cast l1
  have l2' : (pLogical : ℝ) < ((26456 : ℚ) / 100000 : ℝ) := by exact_mod_cast l2
  push_cast at l1' l2'
  obtain ⟨s1, s2⟩ := sqrt_mosca
  have hx1 : (55301 : ℝ) / 100000 < (Real.sqrt moscaBound - 2 * pFail) ^ 2 := by
    unfold pFail; nlinarith
  have hx2 : (Real.sqrt moscaBound - 2 * pFail) ^ 2 < 55303 / 100000 := by
    unfold pFail; nlinarith
  constructor <;> nlinarith

/-- **The paper's `0.861` and `63.3 %`**: from the heuristic estimate `0.99` of the ideal
algorithm. -/
theorem end_to_end_heuristic :
    (861 : ℝ) / 1000 < (Real.sqrt (99 / 100) - 2 * pFail) ^ 2 ∧
      (Real.sqrt (99 / 100) - 2 * pFail) ^ 2 < 862 / 1000 ∧
      (633 : ℝ) / 1000 < (Real.sqrt (99 / 100) - 2 * pFail) ^ 2 * (1 - (pLogical : ℝ)) ∧
      (Real.sqrt (99 / 100) - 2 * pFail) ^ 2 * (1 - (pLogical : ℝ)) < 634 / 1000 := by
  have hs1 : (994987 : ℝ) / 1000000 < Real.sqrt (99 / 100) := by
    rw [show ((994987 : ℝ) / 1000000) = Real.sqrt ((994987 / 1000000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs2 : Real.sqrt (99 / 100) < (994988 : ℝ) / 1000000 := by
    rw [show ((994988 : ℝ) / 1000000) = Real.sqrt ((994988 / 1000000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  obtain ⟨l1, l2⟩ := logical_failure
  have l1' : ((26455 : ℚ) / 100000 : ℝ) < (pLogical : ℝ) := by exact_mod_cast l1
  have l2' : (pLogical : ℝ) < ((26456 : ℚ) / 100000 : ℝ) := by exact_mod_cast l2
  push_cast at l1' l2'
  have hx1 : (8613 : ℝ) / 10000 < (Real.sqrt (99 / 100) - 2 * pFail) ^ 2 := by
    unfold pFail; nlinarith
  have hx2 : (Real.sqrt (99 / 100) - 2 * pFail) ^ 2 < 86132 / 100000 := by
    unfold pFail; nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

/-- **Expected number of runs** at the two per-run probabilities: at most `2.46` and `1.58`. -/
theorem expected_runs :
    1 / ((Real.sqrt moscaBound - 2 * pFail) ^ 2 * (1 - (pLogical : ℝ))) < 246 / 100 ∧
      1 / ((Real.sqrt (99 / 100) - 2 * pFail) ^ 2 * (1 - (pLogical : ℝ))) < 158 / 100 := by
  obtain ⟨h1, _⟩ := end_to_end
  obtain ⟨_, _, h3, _⟩ := end_to_end_heuristic
  constructor
  · rw [div_lt_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

#verify_clean logical_failure
#verify_clean linear_budget
#verify_clean mosca_bound
#verify_clean oracle_bound
#verify_clean oracle_bound_rounded
#verify_clean end_to_end
#verify_clean end_to_end_heuristic
#verify_clean expected_runs

end FormalRV.Audit.IonQ.Resource.Logical
