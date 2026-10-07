# Gidney2025 · Masks and phase gradients

[Paper audit](../../README.md) · [semantic guide](../README.md)

Prepare the states used by masked period finding and adaptive Fourier measurement, with their spectator registers preserved.

**Example.** A reusable phase-gradient state turns addition into a phase on its control; its preparation synthesis error is charged separately from logical noise.

<details>
<summary>Proof modules (8)</summary>

- [GradientPrep](GradientPrep.lean)
- [GradientPrepFramed](GradientPrepFramed.lean)
- [HoarePreparationAdmission](HoarePreparationAdmission.lean)
- [HoarePrepCallCells](HoarePrepCallCells.lean)
- [HoarePrepContracts](HoarePrepContracts.lean)
- [HoarePrepLoops](HoarePrepLoops.lean)
- [HoarePrepPlacement](HoarePrepPlacement.lean)
- [PrepGadgets](PrepGadgets.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
