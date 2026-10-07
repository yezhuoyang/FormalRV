# Gidney2025 · Loop3: state

[Paper audit](../../../../../README.md) · [semantic guide](../../../../README.md)

Define labels, retained state families and arithmetic invariants used by the loop proof. This folder concerns the table-driven modular residue computation. Here “A2” names the third-step repair candidate; it is not the paper’s Assumption 2. Candidate proofs and installed-source proofs have distinct scopes.

**Example.** The invariant records the current accumulator value together with clean temporary cells; the value alone is insufficient.

<details>
<summary>Proof modules (12)</summary>

- [HoareLoop3A2Basis](HoareLoop3A2Basis.lean)
- [HoareLoop3A2Input](HoareLoop3A2Input.lean)
- [HoareLoop3A2InputExact](HoareLoop3A2InputExact.lean)
- [HoareLoop3A2OutputIdentity](HoareLoop3A2OutputIdentity.lean)
- [HoareLoop3A2OutputProducts](HoareLoop3A2OutputProducts.lean)
- [HoareLoop3A2OutputState](HoareLoop3A2OutputState.lean)
- [HoareLoop3A2OutputWork](HoareLoop3A2OutputWork.lean)
- [HoareLoop3A2PostFamily](HoareLoop3A2PostFamily.lean)
- [HoareLoop3A2PostWriter](HoareLoop3A2PostWriter.lean)
- [HoareLoop3A2PreparedPost](HoareLoop3A2PreparedPost.lean)
- [HoareLoop3A2TargetDensity](HoareLoop3A2TargetDensity.lean)
- [HoareLoop3A2WriterAction](HoareLoop3A2WriterAction.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
