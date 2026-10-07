# Gidney2025 · Unloop2: composition

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the reversal of the modular compression.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (8)</summary>

- [HoareUnloop2Coherent](HoareUnloop2Coherent.lean)
- [HoareUnloop2Source](HoareUnloop2Source.lean)
- [HoareUnloop2StepCall](HoareUnloop2StepCall.lean)
- [HoareUnloop2StepCoherent](HoareUnloop2StepCoherent.lean)
- [HoareUnloop2StepSource](HoareUnloop2StepSource.lean)
- [Unloop2Row](Unloop2Row.lean)
- [Unloop2RowCorrect](Unloop2RowCorrect.lean)
- [Unloop2StepRow](Unloop2StepRow.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
