# Gidney2025 · Unloop3: composition

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the measured reversal and phase correction of the third loop.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (19)</summary>

- [HoareUnloop3HalfCells](HoareUnloop3HalfCells.lean)
- [HoareUnloop3HalfLowering](HoareUnloop3HalfLowering.lean)
- [HoareUnloop3RoundCells](HoareUnloop3RoundCells.lean)
- [HoareUnloop3RoundLowering](HoareUnloop3RoundLowering.lean)
- [HoareUnloop3RoundsCells](HoareUnloop3RoundsCells.lean)
- [HoareUnloop3RoundsLowering](HoareUnloop3RoundsLowering.lean)
- [HoareUnloop3StepCells](HoareUnloop3StepCells.lean)
- [HoareUnloop3StepLowering](HoareUnloop3StepLowering.lean)
- [HoareUnloop3StepRow](HoareUnloop3StepRow.lean)
- [HoareUnloop3StepRow/Families](HoareUnloop3StepRow/Families.lean)
- [HoareUnloop3StepRow/Labels](HoareUnloop3StepRow/Labels.lean)
- [HoareUnloop3StrictFamily](HoareUnloop3StrictFamily.lean)
- [HoareUnloop3StrictPairs](HoareUnloop3StrictPairs.lean)
- [HoareUnloop3StrictReadout](HoareUnloop3StrictReadout.lean)
- [HoareUnloop3StrictReadout/Statement14](HoareUnloop3StrictReadout/Statement14.lean)
- [HoareUnloop3StrictSuffix](HoareUnloop3StrictSuffix.lean)
- [HoareUnloop3StrictWhole](HoareUnloop3StrictWhole.lean)
- [HoareUnloop3TopCells](HoareUnloop3TopCells.lean)
- [HoareUnloop3TopLowering](HoareUnloop3TopLowering.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
