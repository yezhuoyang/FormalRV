import FormalRV.Descent.Passes.Noise.StochasticValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `AliceBob.qppm` under independent stochastic faults: the budget of a run at the paper's rates

`AliceBob.qppm` prints, in its `noise` block,

    success : Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ]  ≥  exp(−Λ) · (1/8 − E)
    shots   : ≤ 1 / (exp(−Λ) · (1/8 − E))

`E` the synthesis error of the phase gradient's rotations and `Λ` a bound on the budget
`Σ q/(1 − q)` of the run's locations (`Descent/Passes/Noise/LocatedStochastic.lean`). This file
evaluates the two lines at the two chips of the paper, first at the repetition-cat chip (`d = 15`,
`p_Z = 5·10⁻⁴`):

* `ab_budget`: the locations below, at the rates below, give `Λ ≤ 0.1851`;
* `ab_value`: then `exp(−Λ) · s ≥ 0.1038` for a noiseless bound `s ≥ 1/8 − 10⁻⁷`, so at most
  `9.64` runs are expected for one useful pair (`ab_runs`);
* `ab_budget_paper_time`: with the paper's own shot length in place of the listing's time,
  `Λ ≤ 0.0081`.

For the cat-form stages, from which both chips' encoded stages are lowered, the same budgets with
the cat stage's printed `N_L` (`204,996,943,247` against `189,119,054,885`; the other locations
are the listings', which are the same): `cat_budget` (`Λ ≤ 0.1851`, so `ab_value` and `ab_runs`
apply), `ldpc_cat_budget` (`Λ ≤ 1.7059`) with `ldpc_cat_value` (`≥ 0.0227`, so `ldpc_runs`
applies), and `ldpc_cat_budget_rounds` (`Λ ≤ 1.0804`) with `ldpc_cat_value_rounds` (`≥ 0.0424`, so
`ldpc_runs_rounds` applies). `Validation/CatPointFault` evaluates the cat stage's printed lines
with them.

The two printed lines are proved for this artifact in `Compilation/PrintedSuccess`
(`success_probability_printed`, `expected_runs_printed`). `Validation/PointFault` evaluates them
at the paper's point with `ab_value` and `ab_runs` (`success_at_point`,
`printed_success_at_point`, `expected_runs_at_point`), as `g25_value` does for `Gidney2025.qppm`.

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
* `189,119,054,885` logical measurements and `|Y+⟩` preparations, the `.qppm`'s printed `N_L` at
  the point, `824,213,094` Toffoli states (`|AutoCCZ⟩` in the `.qppm`; the chip takes one `|CCZ⟩`
  state for each) and `2,071` `|T⟩` states, its printed `N_T` (`export_hierarchy --state-counts`,
  md5 `4819be2f0397a4a932770e903d15c5b5` of the joined `.qppm`);
* `5,576,140,721` `|Y+⟩` states from a factory: the count of the chip's listing
  (`Resource/Inputs/Standard/vm.json`), charged at the factory's rate on top of the `.qppm`'s
  locations.

`ab_budget_paper_time` takes `42,026,568,128,832` block-cycles instead: the same 1,686 blocks for
the paper's `24,926,790,112` cycles a shot (`PaperModel.rep_cycles_per_shot`).

## The LDPC-cat chip

`AliceBobLdpc.qppm` holds the program and the noise specification of `AliceBob.qppm`
(`Compilation/LdpcStage`), so the two printed lines are the same and only the locations' rates
and counts differ. The chip keeps 1,379 of the program's 1,686 wires in the block
`[[5045, 1434, 16]]` and the other 307 on repetition-cat blocks of distance 13
(`Resource/Inputs/Standard_ldpc_cat/AliceBobLdpc.layout`).

* `ldpc_budget`: the locations below, with a cycle of every block in each microsecond of the
  listing as `ab_budget` counts the repetition-cat chip, give `Λ ≤ 1.7049`; `ldpc_value`: then
  `exp(−Λ) · s ≥ 0.0227`, at most `44.06` expected runs (`ldpc_runs`);
* `ldpc_budget_rounds`, `ldpc_value_rounds`, `ldpc_runs_rounds`: counting the rounds the listing
  runs, of `3,300 ns` for the block and `1,400 ns` for a repetition block, `Λ ≤ 1.0795`,
  `exp(−Λ) · s ≥ 0.0424` and at most `23.59` expected runs;
* `ldpc_budget_paper_time`: with the paper's own shot length, `Λ ≤ 0.0648`.

The rates are the paper's (Sec. `sec:ldpc-cat` of its source, the paragraph on the logical error
budget):

* one cycle of one repetition-cat block of distance 13: the fit of Eq. `eq:plogical` for one
  logical cycle, `0.12 · 13 · (23 · 5·10⁻⁴)^(0.99 · 7) = 5.67·10⁻¹⁴`, divided by its 13 cycles:
  at most `4.3644·10⁻¹⁵` (`ldpc_rate_rep_law`);
* one cycle of one logical qubit of the block: the fit of Eq. `eq:plogical-ldpc` for one logical
  cycle of one logical qubit, `0.1 · 16 · (29.8 · 5·10⁻⁴)⁸ = 3.89·10⁻¹⁵`, divided by its 16 cycles
  (`ldpc_rate_block_law`); one cycle of the block is its 1,434 logical qubits at that rate, as
  the paper charges the block (Eq. `eq:vol-eff-ldpc`), `3.4837·10⁻¹³`;
* a logical measurement or a `|Y+⟩` preparation of the `.qppm`: one logical cycle of each layer,
  13 cycles of a repetition block and 16 cycles of a logical qubit of the block
  (`6.06·10⁻¹⁴`). The paper gives no rate for one access to the block;
* the factory states as on the repetition-cat chip (`abRateY`, `abRateCCZ`, `abRateT`).

The locations (stated inputs, not proved here), for the listing's time `999,704,798,731,295 ns`
(the VM-validated listing, `Resource/Inputs/Standard_ldpc_cat/vm.json`):

* `999,704,798,732` cycles of the block, one in each microsecond of the listing
  (`ldpc_cycles_cover`). The program has 1,379 wires in the block; the block is charged whole;
* `306,909,373,210,724` cycles of repetition blocks: 307 wires for the same microseconds. The
  covering blocks and the buffers of the listing are not counted as wires: their cycles are
  those of the measurements below;
* the `.qppm`'s `189,119,054,885` logical measurements and `|Y+⟩` preparations, `824,213,094`
  Toffoli states and `2,071` `|T⟩` states, and the listing's `5,576,140,721` `|Y+⟩` states from a
  factory, as on the repetition-cat chip.

These are the locations of the System row of the expected-attempts table
(`export_hierarchy --expected-attempts`, the record `alicebobldpc` of `Shot_count`), which counts
a cycle a microsecond and leaves out the factory's `|Y+⟩` states. `ldpc_budget_rounds` takes the
rounds the VM counts on the listing instead (`maintenance_rounds` of `vm.json`;
`ldpc_rounds_cover`): `302,940,848,101` of the block and `714,074,856,237` of each repetition
block. `ldpc_budget_paper_time` takes the paper's `28,227,082,456` cycles a shot
(`PaperModel.ldpc_cycles_per_shot`).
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
      simpa using! h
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
  capsOf [(3414166421746218, abRateCycle), (189119054885, abRateL), (5576140721, abRateY),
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
  capsOf [(42026568128832, abRateCycle), (189119054885, abRateL), (5576140721, abRateY),
    (824213094, abRateCCZ), (2071, abRateT)]

/-- The block-cycles of `abCapsPaperTime`. -/
theorem paper_block_cycles : (24926790112 : ℕ) * 1686 = 42026568128832 := by norm_num

/-- **The budget at the paper's shot length** is at most `0.0081`: the idle blocks contribute
`0.0023` of it, against `0.1793` of the `0.1851` at the standard listing. -/
theorem ab_budget_paper_time :
    (abCapsPaperTime.map (fun q ↦ q / (1 - q))).sum ≤ 81 / 10000 := by
  rw [abCapsPaperTime, capsOf_budget]
  norm_num [abRateCycle, abRateL, abRateY, abRateCCZ, abRateT]

/-! ## The LDPC-cat chip: the rates -/

/-- One error-correction cycle of one repetition-cat block of distance 13 at `p_Z = 5·10⁻⁴`. -/
noncomputable def ldpcRateRepCycle : ℝ := 12 / 100 * (3637 / 10 ^ 17)

set_option exponentiation.threshold 700 in
/-- The paper's fit for one logical cycle of the repetition layer, divided by its `d = 13` cycles:
`A · (B · p_Z)^(C · 7)` with `A = 0.12`, `B = 23`, `C = 0.99`, `p_Z = 5·10⁻⁴` and
`⌊(13 + 1)/2⌋ = 7`. -/
theorem ldpc_rate_rep_law :
    (12 / 100 : ℝ) * (23 * (5 / 10 ^ 4)) ^ ((99 / 100 : ℝ) * 7) ≤ ldpcRateRepCycle := by
  have hx : (0 : ℝ) ≤ 23 * (5 / 10 ^ 4) := by norm_num
  have hy : (0 : ℝ) ≤ 3637 / 10 ^ 17 := by norm_num
  have key : ((23 : ℝ) * (5 / 10 ^ 4)) ^ ((99 / 100 : ℝ) * 7) ≤ 3637 / 10 ^ 17 := by
    have e1 : ((99 / 100 : ℝ) * 7) = ((693 : ℕ) : ℝ) * (1 / 100 : ℝ) := by norm_num
    have e2 : ((3637 / 10 ^ 17 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) = 3637 / 10 ^ 17 := by
      have h := Real.pow_rpow_inv_natCast hy (n := 100) (by norm_num)
      simpa using! h
    rw [e1, Real.rpow_mul hx, Real.rpow_natCast]
    calc (((23 : ℝ) * (5 / 10 ^ 4)) ^ (693 : ℕ)) ^ (1 / 100 : ℝ)
        ≤ ((3637 / 10 ^ 17 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      _ = 3637 / 10 ^ 17 := e2
  unfold ldpcRateRepCycle
  exact mul_le_mul_of_nonneg_left key (by norm_num)

/-- One error-correction cycle of one logical qubit of the LDPC-cat block `[[5045, 1434, 16]]` at
`p_Z = 5·10⁻⁴`. -/
noncomputable def ldpcRateBlockCycle : ℝ := 1 / 10 * (149 / 10 ^ 4) ^ 8

/-- The paper's fit for one logical cycle of one logical qubit of the block, divided by its
`d = 16` cycles: `A · d · (B · p_Z)^(C · 8) / d` with `A = 0.1`, `B = 29.8`, `C = 1`,
`p_Z = 5·10⁻⁴` and `⌊(16 + 1)/2⌋ = 8`. -/
theorem ldpc_rate_block_law :
    (1 / 10 : ℝ) * 16 * (298 / 10 * (5 / 10 ^ 4)) ^ (1 * 8) / 16 = ldpcRateBlockCycle := by
  unfold ldpcRateBlockCycle; norm_num

/-- One logical measurement or `|Y+⟩` preparation of the `.qppm` on the LDPC-cat chip: a logical
cycle of each layer, 13 cycles of a repetition block and 16 cycles of a logical qubit of the
block. -/
noncomputable def ldpcRateL : ℝ := 13 * ldpcRateRepCycle + 16 * ldpcRateBlockCycle

/-- One error-correction cycle of the block: its 1,434 logical qubits, each at
`ldpcRateBlockCycle`. -/
noncomputable def ldpcRateBlock : ℝ := 1434 * ldpcRateBlockCycle

/-! ## The LDPC-cat chip: Λ at the standard listing, a cycle a microsecond -/

/-- The cycles counted cover the listing's time: `999,704,798,732` cycles of `1 µs`. -/
theorem ldpc_cycles_cover : (999704798731295 : ℕ) ≤ 999704798732 * 1000 := by norm_num

/-- The cycles of `1 µs` in the listing's time, for the 307 wires on repetition blocks. -/
theorem ldpc_rep_cycles : (999704798732 : ℕ) * 307 = 306909373210724 := by norm_num

/-- The rate caps of a run's locations on the LDPC-cat chip: cycles of the block, cycles of
repetition blocks, logical measurements and `|Y+⟩` preparations, `|Y+⟩` states from a factory,
`|CCZ⟩` states and `|T⟩` states. -/
noncomputable def ldpcCaps : List ℝ :=
  capsOf [(999704798732, ldpcRateBlock), (306909373210724, ldpcRateRepCycle),
    (189119054885, ldpcRateL), (5576140721, abRateY), (824213094, abRateCCZ), (2071, abRateT)]

/-- Every rate cap of the run's locations lies in `[0, 1)`. -/
theorem ldpc_caps_mem : ∀ c ∈ ldpcCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by
    norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
      abRateT])

/-- **The budget of a run's locations** on the LDPC-cat chip, at the standard listing, is at most
`1.7049`: the repetition blocks contribute `1.3395` of it and the block `0.3483`. -/
theorem ldpc_budget : (ldpcCaps.map (fun q ↦ q / (1 - q))).sum ≤ 17049 / 10000 := by
  rw [ldpcCaps, capsOf_budget]
  norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
    abRateT]

/-- `exp(0.7049) ≤ 2.0237`. -/
theorem exp_7049_le : Real.exp (7049 / 10000) ≤ 20237 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound on the LDPC-cat chip at the standard listing**: `exp(−1.7049) · s ≥ 0.0227` for
a noiseless bound `s ≥ 1/8 − 10⁻⁷`. -/
theorem ldpc_value (s : ℝ) (hs : 1249999 / 10000000 ≤ s) :
    (227 : ℝ) / 10 ^ 4 ≤ Real.exp (-(17049 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le (exp_nat_add_le (n := 1) (by norm_num) exp_7049_le) (by norm_num)
    (by norm_num) hs

/-- A probability of at least `0.0227` a run is at most `44.06` expected runs. -/
theorem ldpc_runs : (1 : ℝ) / (227 / 10 ^ 4) ≤ 4406 / 100 := by norm_num

/-! ## The LDPC-cat chip: Λ by the rounds the listing runs -/

/-- The rounds counted cover the listing's time: `302,940,848,101` rounds of the block's
`3,300 ns` and `714,074,856,237` rounds of a repetition block's `1,400 ns`. -/
theorem ldpc_rounds_cover :
    (999704798731295 : ℕ) ≤ 302940848101 * 3300 ∧ (999704798731295 : ℕ) ≤ 714074856237 * 1400 := by
  norm_num

/-- The rounds of the 307 wires on repetition blocks. -/
theorem ldpc_rep_rounds : (714074856237 : ℕ) * 307 = 219220980864759 := by norm_num

/-- The caps of `ldpcCaps` with the rounds the listing runs: `302,940,848,101` of the block and
`714,074,856,237` of each repetition block. -/
noncomputable def ldpcCapsRounds : List ℝ :=
  capsOf [(302940848101, ldpcRateBlock), (219220980864759, ldpcRateRepCycle),
    (189119054885, ldpcRateL), (5576140721, abRateY), (824213094, abRateCCZ), (2071, abRateT)]

/-- **The budget by the listing's rounds** is at most `1.0795`: the repetition blocks contribute
`0.9568` of it and the block `0.1055`. -/
theorem ldpc_budget_rounds :
    (ldpcCapsRounds.map (fun q ↦ q / (1 - q))).sum ≤ 10795 / 10000 := by
  rw [ldpcCapsRounds, capsOf_budget]
  norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
    abRateT]

/-- `exp(0.0795) ≤ 1.0828`. -/
theorem exp_795_le : Real.exp (795 / 10000) ≤ 10828 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound by the listing's rounds**: `exp(−1.0795) · s ≥ 0.0424` for a noiseless bound
`s ≥ 1/8 − 10⁻⁷`. -/
theorem ldpc_value_rounds (s : ℝ) (hs : 1249999 / 10000000 ≤ s) :
    (424 : ℝ) / 10 ^ 4 ≤ Real.exp (-(10795 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le (exp_nat_add_le (n := 1) (by norm_num) exp_795_le) (by norm_num)
    (by norm_num) hs

/-- A probability of at least `0.0424` a run is at most `23.59` expected runs. -/
theorem ldpc_runs_rounds : (1 : ℝ) / (424 / 10 ^ 4) ≤ 2359 / 100 := by norm_num

/-! ## The LDPC-cat chip: Λ at the paper's shot length -/

/-- The cycles of the paper's shot, for the 307 wires on repetition blocks. -/
theorem ldpc_paper_rep_cycles : (28227082456 : ℕ) * 307 = 8665714313992 := by norm_num

/-- The caps of `ldpcCaps` with the cycles of the paper's shot, `28,227,082,456` cycles for the
block and for the same 307 wires. -/
noncomputable def ldpcCapsPaperTime : List ℝ :=
  capsOf [(28227082456, ldpcRateBlock), (8665714313992, ldpcRateRepCycle),
    (189119054885, ldpcRateL), (5576140721, abRateY), (824213094, abRateCCZ), (2071, abRateT)]

/-- **The budget at the paper's shot length** is at most `0.0648`: the block and the repetition
blocks contribute `0.0476` of it, against `1.6878` of the `1.7049` at the standard listing. -/
theorem ldpc_budget_paper_time :
    (ldpcCapsPaperTime.map (fun q ↦ q / (1 - q))).sum ≤ 648 / 10000 := by
  rw [ldpcCapsPaperTime, capsOf_budget]
  norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
    abRateT]

/-! ## The cat-form stage

`AliceBobCat.qppm` and `AliceBobLdpcCat.qppm`, from which both chips' encoded stages are lowered,
print the same `success` and `shots` lines (`Compilation/CatPrintedSuccess`); their locations
differ from the standard stage's only in the logical measurements and `|Y+⟩` preparations: the
printed `N_L` at the point is `204,996,943,247` (`export_hierarchy --state-counts` on the cat
`.qppm`), against `189,119,054,885`. The Toffoli states (`824,213,094`), the `|T⟩` states
(`2,071`) and the 25 synthesis requests are the same, and so are the listings, so the block-cycles,
the rounds and the factory's `|Y+⟩` states are those above. -/

/-- The rate caps of a run of the cat-form stage on the repetition-cat chip: `abCaps` with the cat
stage's logical measurements and `|Y+⟩` preparations. -/
noncomputable def catCaps : List ℝ :=
  capsOf [(3414166421746218, abRateCycle), (204996943247, abRateL), (5576140721, abRateY),
    (824213094, abRateCCZ), (2071, abRateT)]

/-- Every rate cap of a run of the cat-form stage lies in `[0, 1)`. -/
theorem cat_caps_mem : ∀ c ∈ catCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by norm_num [abRateCycle, abRateL, abRateY, abRateCCZ, abRateT])

/-- **The budget of a run of the cat-form stage** at the standard listing is at most `0.1851`
(`0.184955`), so `ab_value` and `ab_runs` apply to it: at least `0.1038` a run, at most `9.64`
expected runs. -/
theorem cat_budget : (catCaps.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000 := by
  rw [catCaps, capsOf_budget]; norm_num [abRateCycle, abRateL, abRateY, abRateCCZ, abRateT]

/-- The rate caps of a run of the cat-form stage on the LDPC-cat chip, a cycle of every block in
each microsecond: `ldpcCaps` with the cat stage's logical measurements and `|Y+⟩`
preparations. -/
noncomputable def ldpcCatCaps : List ℝ :=
  capsOf [(999704798732, ldpcRateBlock), (306909373210724, ldpcRateRepCycle),
    (204996943247, ldpcRateL), (5576140721, abRateY), (824213094, abRateCCZ), (2071, abRateT)]

/-- Every rate cap of `ldpcCatCaps` lies in `[0, 1)`. -/
theorem ldpc_cat_caps_mem : ∀ c ∈ ldpcCatCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by
    norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
      abRateT])

/-- **The budget of a run of the cat-form stage on the LDPC-cat chip**, a cycle of every block in
each microsecond, is at most `1.7059` (`1.70580`). -/
theorem ldpc_cat_budget : (ldpcCatCaps.map (fun q ↦ q / (1 - q))).sum ≤ 17059 / 10000 := by
  rw [ldpcCatCaps, capsOf_budget]
  norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
    abRateT]

/-- `exp(0.7059) ≤ 2.0257`. -/
theorem exp_7059_le : Real.exp (7059 / 10000) ≤ 20257 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound of the cat-form stage on the LDPC-cat chip**: `exp(−1.7059) · s ≥ 0.0227` for a
noiseless bound `s ≥ 1/8 − 10⁻⁷`, so `ldpc_runs` applies: at most `44.06` expected runs. -/
theorem ldpc_cat_value (s : ℝ) (hs : 1249999 / 10000000 ≤ s) :
    (227 : ℝ) / 10 ^ 4 ≤ Real.exp (-(17059 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le (exp_nat_add_le (n := 1) (by norm_num) exp_7059_le) (by norm_num)
    (by norm_num) hs

/-- The rate caps of a run of the cat-form stage on the LDPC-cat chip by the rounds its listing
runs: `ldpcCapsRounds` with the cat stage's logical measurements and `|Y+⟩` preparations. -/
noncomputable def ldpcCatCapsRounds : List ℝ :=
  capsOf [(302940848101, ldpcRateBlock), (219220980864759, ldpcRateRepCycle),
    (204996943247, ldpcRateL), (5576140721, abRateY), (824213094, abRateCCZ), (2071, abRateT)]

/-- **The budget of a run of the cat-form stage by the listing's rounds** is at most `1.0804`
(`1.08036`). -/
theorem ldpc_cat_budget_rounds :
    (ldpcCatCapsRounds.map (fun q ↦ q / (1 - q))).sum ≤ 10804 / 10000 := by
  rw [ldpcCatCapsRounds, capsOf_budget]
  norm_num [ldpcRateBlock, ldpcRateBlockCycle, ldpcRateRepCycle, ldpcRateL, abRateY, abRateCCZ,
    abRateT]

/-- `exp(0.0804) ≤ 1.0838`. -/
theorem exp_804_le : Real.exp (804 / 10000) ≤ 10838 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound of the cat-form stage by the listing's rounds**: `exp(−1.0804) · s ≥ 0.0424` for
a noiseless bound `s ≥ 1/8 − 10⁻⁷`, so `ldpc_runs_rounds` applies: at most `23.59` expected
runs. -/
theorem ldpc_cat_value_rounds (s : ℝ) (hs : 1249999 / 10000000 ≤ s) :
    (424 : ℝ) / 10 ^ 4 ≤ Real.exp (-(10804 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le (exp_nat_add_le (n := 1) (by norm_num) exp_804_le) (by norm_num)
    (by norm_num) hs

#verify_clean rate_cycle_law
#verify_clean rate_L_law
#verify_clean ab_caps_mem
#verify_clean ab_budget
#verify_clean exp_1851_le
#verify_clean ab_value
#verify_clean ab_runs
#verify_clean paper_block_cycles
#verify_clean ab_budget_paper_time
#verify_clean ldpc_rate_rep_law
#verify_clean ldpc_rate_block_law
#verify_clean ldpc_cycles_cover
#verify_clean ldpc_rep_cycles
#verify_clean ldpc_caps_mem
#verify_clean ldpc_budget
#verify_clean exp_7049_le
#verify_clean ldpc_value
#verify_clean ldpc_runs
#verify_clean ldpc_rounds_cover
#verify_clean ldpc_rep_rounds
#verify_clean ldpc_budget_rounds
#verify_clean exp_795_le
#verify_clean ldpc_value_rounds
#verify_clean ldpc_runs_rounds
#verify_clean ldpc_paper_rep_cycles
#verify_clean ldpc_budget_paper_time
#verify_clean cat_caps_mem
#verify_clean cat_budget
#verify_clean ldpc_cat_caps_mem
#verify_clean ldpc_cat_budget
#verify_clean exp_7059_le
#verify_clean ldpc_cat_value
#verify_clean ldpc_cat_budget_rounds
#verify_clean exp_804_le
#verify_clean ldpc_cat_value_rounds

end FormalRV.Audit.AliceBob.Compilation
