# Gidney2025 · Paper point and regression checks

[Paper audit](../../README.md) · [semantic guide](../README.md)

Connect the certified RSA-2048 residue data to the parsed requirements and the compiled program’s specification. Regression modules preserve counterexamples and contract boundary checks.

**Example.** An admissible small witness shows consistency; PaperPointRequires separately establishes all 65 parsed requirements at the paper parameter point (the RSA-2048 instance `Resource/Inputs/Instance/rsa2048.inputs`: 20,980 primes since 2026-11-02, one window-logarithm table `DLW`, `trunc = N >> 2015`).

[PaperPointTables](PaperPointTables.lean) constructs the arrays (the context and the loop-3 block functions are [PointContext](PointContext.lean)'s, shared with the [Gidney2025Fixed](../../../Gidney2025Fixed/Semantic/README.md) and [AliceBob](../../../AliceBob/Semantic/README.md) points) and instantiates the two lookup-table conjuncts, which [BlockTables](BlockTables.lean) and [BlockTableLaws](BlockTableLaws.lean) prove for the numbers of any point, [PaperPointRequires](PaperPointRequires.lean) proves admissibility (the 65th requirement, that the primes are a residue system, from `paper_point_crtUnits`: the 20,980 certified primes are distinct), and [PaperPointEndToEnd](PaperPointEndToEnd.lean) instantiates the compiled specification. Its open hypotheses are the paper’s Assumption 2 (`Assumption2 uP`, on the ideal masked state) and the machine layout; the readout gap of theorem T7 of the S2 repair is proved from the requirements (`readoutGap_of_top`). The instance’s margin is proved in numbers (`paper_point_margin`: readout gap at most 3·10⁻⁶, masked-state distance at most 71/2000, mask share 2^28/4,753,864,465), and under `Assumption2 uP` alone the program’s success mass at the point is at least 13/100 (`paper_point_success_mass`).

[PaperPointAccumulator](PaperPointAccumulator.lean) (S2 stage 6, T4 at the point): the parsed requirements hold at the point, the reconstruction law among them (finding S12), so for every exponent word and mask value the accumulator word is within cyclic distance 168,516 of the ideal word modulo `N >> 2015 = 4,753,864,465`, with no hypothesis left.

[PaperPointMaskedState](PaperPointMaskedState.lean) (S2 stage 6, T5 and T6 at the point): the program's masked state is within squared distance 2·168,516/2^28 (about 1.26e-3) of the ideal masked state, and √progMass ≥ √(mass of the ideal word under the program's readout) − √(2·168,516/2^28), a loss of at most 0.0355 in amplitude, with no hypothesis left. The masses are those of the parsed `outcomes` event, the good-pair test at the two record words as recorded (finding S14). The ideal word's mass itself is not bounded here.

[PaperPointMultiRun](PaperPointMultiRun.lean): the multi-run event at the point: a run is useful with probability at least `0.9252` under the paper's Assumption 2 for that event (`paper_point_useful_mass`), `s + 1 = 9` useful runs take at most `9.73` expected runs for independent runs (`paper_point_expected_runs`), and `9` useful samples give the factors (`recoverAny_at_point`). Under independent stochastic faults of budget `Λ` a run is useful with probability at least `exp(−Λ)·(0.9252 − 2·10⁻⁹·32)` (`success_at_paper_point_with_faults`), `0.3270` at the System row's `Λ = 1.0397` (`g25_value_useful`), so nine useful runs take at most `27.53` expected runs (`paper_point_expected_runs_fault`); this is the audit's shot count since 2 November 2026 (`compiler/analysis/system_sensitivity/shot_count.ml`). `linear_count_not_implied_at_point`: the paper's linear count `1 − S − ε/S` does not follow from the deviation bound (an authors' gap): a reference failing with probability `0.0482` and a state at squared distance `0.00075 ≤ 2δ/W` can fail with probability `0.0606`, more than the reference's failure plus `δ/W`.

<details>
<summary>Proof modules (11)</summary>

- [HoareLookup4Regression](HoareLookup4Regression.lean)
- [PaperPointAccumulator](PaperPointAccumulator.lean)
- [PaperPointEndToEnd](PaperPointEndToEnd.lean)
- [PaperPointMaskedState](PaperPointMaskedState.lean)
- [PaperPointMultiRun](PaperPointMultiRun.lean)
- [PaperPointRequires](PaperPointRequires.lean)
- [BlockTables](BlockTables.lean)
- [BlockTableLaws](BlockTableLaws.lean)
- [PaperPointTables](PaperPointTables.lean)
- [PointContext](PointContext.lean)
- [ReadoutContractRegression](ReadoutContractRegression.lean)
- [VentContractRegression](VentContractRegression.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
