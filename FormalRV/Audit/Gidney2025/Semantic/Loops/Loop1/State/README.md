# Gidney2025 · Loop1: state

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Define labels, retained state families and arithmetic invariants used by the loop proof. This folder concerns the windowed lookup-addition that accumulates a discrete logarithm.

**Example.** The invariant records the current accumulator value together with clean temporary cells; the value alone is insufficient.

<details>
<summary>Proof modules (1)</summary>

- [HoareLoop1Value](HoareLoop1Value.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
