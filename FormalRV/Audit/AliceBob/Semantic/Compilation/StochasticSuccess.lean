import FormalRV.Descent.Passes.Noise.StochasticValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `AliceBob.qppm` under independent stochastic faults: the budget of a run at the paper's rates

`AliceBob.qppm` prints, in its `noise` block,

    success : Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ]  ≥  exp(−Λ) · (1/8 − E)
    shots   : ≤ 1 / (exp(−Λ) · (1/8 − E))

`E` the synthesis error of the phase gradient's rotations and `Λ` a bound on the budget
`Σ q/(1 − q)` of the run's locations (`Descent/Passes/Noise/LocatedStochastic.lean`). This file
evaluates the two lines at the repetition-cat chip of the paper (`d = 15`, `p_Z = 5·10⁻⁴`):

* `ab_budget`: the locations below, at the rates below, give `Λ ≤ 0.1851`;
* `ab_value`: then `exp(−Λ) · s ≥ 0.1038` for a noiseless bound `s ≥ 1/8 − 10⁻⁷`, so at most
  `9.64` runs are expected for one useful pair (`ab_runs`);
* `ab_budget_paper_time`: with the paper's own shot length in place of the listing's time,
  `Λ ≤ 0.0081`.

The two printed lines themselves are not proved for this artifact: the semantic row of `main` and
the compilation under the Toffoli form of this program have no Lean proof
(`FormalRV/Audit/AliceBob/Semantic/README.md`). `ab_value` is the arithmetic that the proof of the
`success` line will instantiate, as `g25_value` is for `Gidney2025.qppm`.

## The rates: the paper's (Sec. `sec:C7-budget`)

* one error-correction cycle of one repetition-cat block of distance 15: the paper's fit
  `p_logical(p_Z, d) = A · d · (B · p_Z)^(C · ⌊(d+1)/2⌋)` for one logical cycle (`d` error-correction
  cycles), `A = 0.12`, `B = 23`, `C = 0.99` (its Eq. `eq:plogical`), divided by `d`:
  `0.12 · (23 · 5·10⁻⁴)^(0.99 · 8) ≤ 5.2476·10⁻¹⁷` (`rate_cycle_law`). The paper extrapolates the
  fit from logical error probabilities above `10⁻⁸`;
* a logical measurement or a `|Y+⟩` preparation of the `.qppm`: one logical cycle, 15 cycles at
  that rate (`rate_L_law`), `7.8714·10⁻¹⁶` (the paper prints `7.87·10⁻¹⁶`);
* a `|Y+⟩` state the listing takes from a factory (the paper's `|i⟩`): `9.43·10⁻¹³`;
* a `|CCZ⟩` state (the paper's `|C_X C_X X⟩`): `2.02·10⁻¹³`;
* a `|T⟩` state: `10⁻⁷`. The paper states no source of `|T⟩` states and no preparation of the phase
  gradient (finding A17); the value is Gidney 2025's.

## The locations (stated inputs, not proved here)

* `3,414,166,421,746,218` block-cycles: the program's 1,686 blocks (`top`) for the standard
  listing's time, `2,025,009,740,062,490 ns` (the VM-validated listing,
  `Resource/Inputs/Standard/vm.json`), in cycles of the paper's `1 µs`, rounded up (the listing's
  own round is `1,100 ns`, so this over-counts). The paper counts 1,433 logical qubits and its
  routing as about 180 more;
* `204,996,943,247` logical measurements and `|Y+⟩` preparations, the `.qppm`'s printed `N_L` at
  the point, `824,213,094` `|CCZ⟩` states and `2,071` `|T⟩` states, its printed `N_T`
  (`export_hierarchy --state-counts`, md5 `6570d5637b3ef04a04b386097278902a` of the joined `.qppm`);
* `5,576,140,721` `|Y+⟩` states from a factory: the count of the listing (`vm.json`). The encoded
  stage fuses most `|Y+⟩` preparations of the `.qppm` into transversal CNOT gates; the ones that
  remain are charged at the factory's rate on top of their logical cycle.

`ab_budget_paper_time` takes `42,026,568,128,832` block-cycles instead: the same 1,686 blocks for
the paper's `24,926,790,112` cycles a shot (`PaperModel.rep_cycles_per_shot`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Descent.Passes

/-! ## The rates -/

/-- One error-correction cycle of one repetition-cat block of distance 15 at `p_Z = 5·10⁻⁴`. -/
noncomputable def abRateCycle : ℝ := 12 / 100 * (4373 / 10 ^ 19)

/-- The paper's fit for one logical cycle, divided by its `d` cycles: `A · (B · p_Z)^(C · 8)` with
`A = 0.12`, `B = 23`, `C = 0.99`, `p_Z = 5·10⁻⁴` and `⌊(15 + 1)/2⌋ = 8`. -/
theorem rate_cycle_law :
    (12 / 100 : ℝ) * (23 * (5 / 10 ^ 4)) ^ ((99 / 100 : ℝ) * 8) ≤ abRateCycle := by
  have hx : (0 : ℝ) ≤ 23 * (5 / 10 ^ 4) := by norm_num
  have hy : (0 : ℝ) ≤ 4373 / 10 ^ 19 := by norm_num
  have key : ((23 : ℝ) * (5 / 10 ^ 4)) ^ ((99 / 100 : ℝ) * 8) ≤ 4373 / 10 ^ 19 := by
    have e1 : ((99 / 100 : ℝ) * 8) = ((198 : ℕ) : ℝ) * (1 / 25 : ℝ) := by norm_num
    have e2 : ((4373 / 10 ^ 19 : ℝ) ^ (25 : ℕ)) ^ (1 / 25 : ℝ) = 4373 / 10 ^ 19 := by
      have h := Real.pow_rpow_inv_natCast hy (n := 25) (by norm_num)
      simpa using h
    rw [e1, Real.rpow_mul hx, Real.rpow_natCast]
    calc (((23 : ℝ) * (5 / 10 ^ 4)) ^ (198 : ℕ)) ^ (1 / 25 : ℝ)
        ≤ ((4373 / 10 ^ 19 : ℝ) ^ (25 : ℕ)) ^ (1 / 25 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      _ = 4373 / 10 ^ 19 := e2
  unfold abRateCycle
  exact mul_le_mul_of_nonneg_left key (by norm_num)

/-- One logical measurement or `|Y+⟩` preparation: a logical cycle of distance 15. -/
noncomputable def abRateL : ℝ := 15 * abRateCycle

/-- A logical cycle is `d = 15` error-correction cycles. -/
theorem rate_L_law : abRateL = 15 * abRateCycle := rfl

/-- One `|Y+⟩` state from its factory, the paper's `|i⟩`. -/
noncomputable def abRateY : ℝ := 943 / 10 ^ 15

/-- One `|CCZ⟩` state, the paper's `|C_X C_X X⟩`. -/
noncomputable def abRateCCZ : ℝ := 202 / 10 ^ 15

/-- One `|T⟩` state: Gidney 2025's value; the paper states none. -/
noncomputable def abRateT : ℝ := 1 / 10 ^ 7

/-! ## Λ at the standard listing -/

/-- The rate caps of a run's locations: block-cycles, logical measurements and `|Y+⟩`
preparations, `|Y+⟩` states from a factory, `|CCZ⟩` states and `|T⟩` states. -/
noncomputable def abCaps : List ℝ :=
  capsOf [(3414166421746218, abRateCycle), (204996943247, abRateL), (5576140721, abRateY),
    (824213094, abRateCCZ), (2071, abRateT)]

/-- Every rate cap of the run's locations lies in `[0, 1)`. -/
theorem ab_caps_mem : ∀ c ∈ abCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by norm_num [abRateCycle, abRateL, abRateY, abRateCCZ, abRateT])

/-- **The budget of a run's locations** at the standard listing is at most `0.1851`. -/
theorem ab_budget : (abCaps.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000 := by
  rw [abCaps, capsOf_budget]; norm_num [abRateCycle, abRateL, abRateY, abRateCCZ, abRateT]

/-- `exp(0.1851) ≤ 1.2034`. -/
theorem exp_1851_le : Real.exp (1851 / 10000) ≤ 12034 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound at the standard listing**: `exp(−0.1851) · s ≥ 0.1038` for a noiseless bound
`s ≥ 1/8 − 10⁻⁷`. -/
theorem ab_value (s : ℝ) (hs : 1249999 / 10000000 ≤ s) :
    (1038 : ℝ) / 10 ^ 4 ≤ Real.exp (-(1851 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le exp_1851_le (by norm_num) (by norm_num) hs

/-- A probability of at least `0.1038` a run is at most `9.64` expected runs. -/
theorem ab_runs : (1 : ℝ) / (1038 / 10 ^ 4) ≤ 964 / 100 := by norm_num

/-! ## Λ at the paper's shot length -/

/-- The caps of `abCaps` with the block-cycles of the paper's shot, `24,926,790,112` cycles on the
same 1,686 blocks. -/
noncomputable def abCapsPaperTime : List ℝ :=
  capsOf [(42026568128832, abRateCycle), (204996943247, abRateL), (5576140721, abRateY),
    (824213094, abRateCCZ), (2071, abRateT)]

/-- The block-cycles of `abCapsPaperTime`. -/
theorem paper_block_cycles : (24926790112 : ℕ) * 1686 = 42026568128832 := by norm_num

/-- **The budget at the paper's shot length** is at most `0.0081`: the idle blocks contribute
`0.0023` of it, against `0.1793` of the `0.1851` at the standard listing. -/
theorem ab_budget_paper_time :
    (abCapsPaperTime.map (fun q ↦ q / (1 - q))).sum ≤ 81 / 10000 := by
  rw [abCapsPaperTime, capsOf_budget]
  norm_num [abRateCycle, abRateL, abRateY, abRateCCZ, abRateT]

#verify_clean rate_cycle_law
#verify_clean rate_L_law
#verify_clean ab_caps_mem
#verify_clean ab_budget
#verify_clean exp_1851_le
#verify_clean ab_value
#verify_clean ab_runs
#verify_clean paper_block_cycles
#verify_clean ab_budget_paper_time

end FormalRV.Audit.AliceBob.Compilation
