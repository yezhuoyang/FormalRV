# Gidney2025 · Loop1: composition

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Compose the actual call sequence from its callees’ parsed pre/postconditions. This folder concerns the windowed lookup-addition that accumulates a discrete logarithm.

**Example.** If {P} A {R} and {R} B {Q}, sequencing gives {P} A;B {Q}. The intermediate R must be derived from A, not assumed.

<details>
<summary>Proof modules (15)</summary>

- [HoareLoop1AdderContract](HoareLoop1AdderContract.lean)
- [HoareLoop1CallContract](HoareLoop1CallContract.lean)
- [HoareLoop1Coherent](HoareLoop1Coherent.lean)
- [HoareLoop1Contract](HoareLoop1Contract.lean)
- [HoareLoop1CopyCells](HoareLoop1CopyCells.lean)
- [HoareLoop1CopyContract](HoareLoop1CopyContract.lean)
- [HoareLoop1CopyRows](HoareLoop1CopyRows.lean)
- [HoareLoop1Lookup](HoareLoop1Lookup.lean)
- [HoareLoop1LookupAgreement](HoareLoop1LookupAgreement.lean)
- [HoareLoop1LookupContract](HoareLoop1LookupContract.lean)
- [HoareLoop1Lowering](HoareLoop1Lowering.lean)
- [HoareLoop1MarginalRows](HoareLoop1MarginalRows.lean)
- [HoareLoop1MarginalRules](HoareLoop1MarginalRules.lean)
- [HoareLoop1ProductRows](HoareLoop1ProductRows.lean)
- [HoareLoop1TailRows](HoareLoop1TailRows.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
