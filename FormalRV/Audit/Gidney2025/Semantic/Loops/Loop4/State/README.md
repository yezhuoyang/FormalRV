# Gidney2025 · Loop4: state

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Define labels, retained state families and arithmetic invariants used by the loop proof. This folder concerns the residue-dependent contribution to the result accumulator.

**Example.** The invariant records the current accumulator value together with clean temporary cells; the value alone is insufficient.

<details>
<summary>Proof modules (4)</summary>

- [HoareLoop4LookupArithmetic](HoareLoop4LookupArithmetic.lean)
- [HoareLoop4StepOutput](HoareLoop4StepOutput.lean)
- [HoareLoop4TableAtoms](HoareLoop4TableAtoms.lean)
- [HoareLoop4TableLaws](HoareLoop4TableLaws.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
