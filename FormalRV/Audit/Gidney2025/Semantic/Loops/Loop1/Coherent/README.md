# Gidney2025 · Loop1: coherent

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Track arbitrary superpositions and every measurement branch, including relative phases. This folder concerns the windowed lookup-addition that accumulates a discrete logarithm.

**Example.** After X readout a branch may acquire (−1)^f(x). The correction must remove the x-dependent sign before branches are merged.

<details>
<summary>Proof modules (7)</summary>

- [HoareLoop1CohAdder](HoareLoop1CohAdder.lean)
- [HoareLoop1CohCore](HoareLoop1CohCore.lean)
- [HoareLoop1CohPair](HoareLoop1CohPair.lean)
- [HoareLoop1CohRow](HoareLoop1CohRow.lean)
- [HoareLoop1CohStages](HoareLoop1CohStages.lean)
- [HoareLoop1CohTools](HoareLoop1CohTools.lean)
- [HoareLoop1CohWindow](HoareLoop1CohWindow.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
