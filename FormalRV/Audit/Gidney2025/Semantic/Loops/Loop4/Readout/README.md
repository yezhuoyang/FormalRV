# Gidney2025 · Loop4: readout

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md)

Connect readout records to the loop’s retained data and subsequent corrections. This folder concerns the residue-dependent contribution to the result accumulator.

**Example.** A measurement produces both an output branch and a record; its consumer must use that same record, at a fresh in-bounds location.

<details>
<summary>Proof modules (8)</summary>

- [HoareLoop4AdderReadout](HoareLoop4AdderReadout.lean)
- [HoareLoop4ConditionalGraphRows](HoareLoop4ConditionalGraphRows.lean)
- [HoareLoop4FirstReadoutGraph](HoareLoop4FirstReadoutGraph.lean)
- [HoareLoop4GraphStepContract](HoareLoop4GraphStepContract.lean)
- [HoareLoop4ProductGraphRows](HoareLoop4ProductGraphRows.lean)
- [HoareLoop4ReadoutGraphBindings](HoareLoop4ReadoutGraphBindings.lean)
- [HoareLoop4SecondReadoutGraph](HoareLoop4SecondReadoutGraph.lean)
- [HoareLoop4WholeGraphRows](HoareLoop4WholeGraphRows.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
