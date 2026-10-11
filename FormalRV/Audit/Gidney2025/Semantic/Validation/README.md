# Gidney2025 · Paper point and regression checks

[Paper audit](../../README.md) · [semantic guide](../README.md)

Connect the certified RSA-2048 residue data to the parsed requirements and the compiled program’s specification. Regression modules preserve counterexamples and contract boundary checks.

**Example.** An admissible small witness shows consistency; PaperPointRequires separately establishes all 64 parsed requirements at the paper parameter point (the RSA-2048 instance `Resource/Inputs/Instance/rsa2048.inputs`: 21,696 primes, one window-logarithm table `DLW`, `trunc = N >> 2015`).

[PaperPointTables](PaperPointTables.lean) constructs the arrays, [PaperPointTableLaws](PaperPointTableLaws.lean) proves the two lookup-table conjuncts, [PaperPointRequires](PaperPointRequires.lean) proves admissibility, and [PaperPointEndToEnd](PaperPointEndToEnd.lean) instantiates the compiled specification. Assumption 2 and machine-layout hypotheses remain explicit.

[PaperPointAccumulator](PaperPointAccumulator.lean) (S2 stage 6, T4 at the point): the 21,696 primes are distinct, so the prime table satisfies the reconstruction law that the parsed requirements do not state, and for every exponent word and mask value the accumulator word is within cyclic distance 168,516 of the ideal word modulo `N >> 2015 = 4,753,864,465`, with no hypothesis left.

[PaperPointMaskedState](PaperPointMaskedState.lean) (S2 stage 6, T5 and T6 at the point): the program's masked state is within squared distance 2·168,516/2^28 (about 1.26e-3) of the ideal masked state, and √progMass ≥ √(mass of the ideal word under the program's readout) − √(2·168,516/2^28), a loss of at most 0.0355 in amplitude, with no hypothesis left. The ideal word's mass itself is not bounded here.

<details>
<summary>Proof modules (9)</summary>

- [HoareLookup4Regression](HoareLookup4Regression.lean)
- [PaperPointAccumulator](PaperPointAccumulator.lean)
- [PaperPointEndToEnd](PaperPointEndToEnd.lean)
- [PaperPointMaskedState](PaperPointMaskedState.lean)
- [PaperPointRequires](PaperPointRequires.lean)
- [PaperPointTableLaws](PaperPointTableLaws.lean)
- [PaperPointTables](PaperPointTables.lean)
- [ReadoutContractRegression](ReadoutContractRegression.lean)
- [VentContractRegression](VentContractRegression.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
