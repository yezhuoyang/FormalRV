# Gidney2025 · Loop2: composition

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the modular compression of the discrete-log register.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (12)</summary>

- [HoareLoop2](HoareLoop2.lean)
- [HoareLoop2Coherent](HoareLoop2Coherent.lean)
- [HoareLoop2Core](HoareLoop2Core.lean)
- [HoareLoop2Source](HoareLoop2Source.lean)
- [HoareLoop2StepCoherent](HoareLoop2StepCoherent.lean)
- [HoareLoop2StepSource](HoareLoop2StepSource.lean)
- [Loop2Arith](Loop2Arith.lean)
- [Loop2Inverse](Loop2Inverse.lean)
- [Loop2Reduction](Loop2Reduction.lean)
- [Loop2Row](Loop2Row.lean)
- [Loop2RowCorrect](Loop2RowCorrect.lean)
- [Loop2StepRow](Loop2StepRow.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
