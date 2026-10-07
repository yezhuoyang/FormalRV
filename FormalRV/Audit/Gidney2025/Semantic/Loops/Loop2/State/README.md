# Gidney2025 · Loop2: state

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Define labels, retained state families and arithmetic invariants used by the loop proof. This folder concerns the modular compression of the discrete-log register.

**Example.** The invariant records the current accumulator value together with clean temporary cells; the value alone is insufficient.

<details>
<summary>Proof modules (3)</summary>

- [Loop2FoldState](Loop2FoldState.lean)
- [Loop2LoopValue](Loop2LoopValue.lean)
- [Loop2Value](Loop2Value.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
