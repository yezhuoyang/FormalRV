# Gidney2025 · Loop4: locality

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Prove register support and spectator preservation needed by the surrounding composition. This folder concerns the residue-dependent contribution to the result accumulator.

**Example.** A gadget acting on register A must preserve an entangled spectator B in the sense required by its framed assertion.

<details>
<summary>Proof modules (7)</summary>

- [HoareLoop4ArithmeticFrame](HoareLoop4ArithmeticFrame.lean)
- [HoareLoop4LoopLabels](HoareLoop4LoopLabels.lean)
- [HoareLoop4LoopLocality](HoareLoop4LoopLocality.lean)
- [HoareLoop4ReleaseLabels](HoareLoop4ReleaseLabels.lean)
- [HoareLoop4StepLabels](HoareLoop4StepLabels.lean)
- [HoareLoop4StepRecordConsume](HoareLoop4StepRecordConsume.lean)
- [HoareLoop4StepSupport](HoareLoop4StepSupport.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
