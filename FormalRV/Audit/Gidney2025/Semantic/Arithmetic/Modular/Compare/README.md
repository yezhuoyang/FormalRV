# Gidney2025 · Modular arithmetic: comparator

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md) · [Modular arithmetic and comparison](../README.md)

The measured comparator `gidneyCompare`: its coherent pair channel and overflow phase (`HoareCompareSweep`, over the measured inversion of its forward carry cells in `HoareCompareInverse`), the binding to the parsed call (`HoareCompareSource`), the owned wires and the body's avoidance of the rest (`HoareCompareWriters`, `HoareCompareContract`), the coherent leaf row at its placement (`HoareCompareCoherent`) and its use on caller families (`HoareCompareCoherentUse`, `HoareCompareInput`, `HoareCompareConsume`). `HoareCompareRelease` shows that the adder's AND-NOT release is not the comparator's inverse.

<details>
<summary>Proof modules (10)</summary>

- [HoareCompareCoherent](HoareCompareCoherent.lean)
- [HoareCompareCoherentUse](HoareCompareCoherentUse.lean)
- [HoareCompareConsume](HoareCompareConsume.lean)
- [HoareCompareContract](HoareCompareContract.lean)
- [HoareCompareInput](HoareCompareInput.lean)
- [HoareCompareInverse](HoareCompareInverse.lean)
- [HoareCompareRelease](HoareCompareRelease.lean)
- [HoareCompareSource](HoareCompareSource.lean)
- [HoareCompareSweep](HoareCompareSweep.lean)
- [HoareCompareWriters](HoareCompareWriters.lean)

</details>
