# Gidney2025 · Loop3: state

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Define labels, retained state families and arithmetic invariants used by the loop proof. This folder concerns the table-driven modular residue computation.

**Example.** The invariant records the current accumulator value together with clean temporary cells; the value alone is insufficient.

<details>
<summary>Proof modules (11)</summary>

- [HoareLoop3BodyBasis](HoareLoop3BodyBasis.lean)
- [HoareLoop3BodyInput](HoareLoop3BodyInput.lean)
- [HoareLoop3BodyInputExact](HoareLoop3BodyInputExact.lean)
- [HoareLoop3BodyOutputIdentity](HoareLoop3BodyOutputIdentity.lean)
- [HoareLoop3BodyOutputProducts](HoareLoop3BodyOutputProducts.lean)
- [HoareLoop3BodyOutputState](HoareLoop3BodyOutputState.lean)
- [HoareLoop3BodyOutputWork](HoareLoop3BodyOutputWork.lean)
- [HoareLoop3BodyPostFamily](HoareLoop3BodyPostFamily.lean)
- [HoareLoop3BodyPostWriter](HoareLoop3BodyPostWriter.lean)
- [HoareLoop3BodyTargetDensity](HoareLoop3BodyTargetDensity.lean)
- [HoareLoop3BodyWriterAction](HoareLoop3BodyWriterAction.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
