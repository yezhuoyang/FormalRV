# Gidney2025 · Readout probabilities and framing

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Separate the post-measurement retained state from the probability assigned to each classical record. Framed rows preserve spectator registers as well.

**Example.** For a normalized a|0⟩+b|1⟩, Z readout has probabilities |a|² and |b|². For an unnormalized input, the total mass is the input trace, not automatically 1.

[OutcomesChain](OutcomesChain.lean) reads the parsed `outcomes` event of the top row: the Ekerå–Håstad good-pair test at the two record words as recorded, the first nonzero (`source_outcome_iff`, through `TopFramed.t_source_event_iff`). Since 2026-10-11 the program applies no `wordRev` to them (finding S14 of the [soundness audit](../../../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md)); `readout_reverse_eq` concerns the data wires of `gQftMeasure`, whose `ensures` keeps `wordRev`.

<details>
<summary>Proof modules (21)</summary>

- [HoareAdderReadoutChain](HoareAdderReadoutChain.lean)
- [HoareAnfReadoutRelease](HoareAnfReadoutRelease.lean)
- [HoareAnfReadoutVent](HoareAnfReadoutVent.lean)
- [HoareMzCells](HoareMzCells.lean)
- [HoareMzFramedRow](HoareMzFramedRow.lean)
- [HoareOutcomes](HoareOutcomes.lean)
- [HoareReadoutContracts](HoareReadoutContracts.lean)
- [HoareReadoutCore](HoareReadoutCore.lean)
- [HoareReadoutFamily](HoareReadoutFamily.lean)
- [HoareReadoutFrame](HoareReadoutFrame.lean)
- [HoareXReadoutBranches](HoareXReadoutBranches.lean)
- [HoareXReadoutGraphRetain](HoareXReadoutGraphRetain.lean)
- [HoareXReadoutGraphWeights](HoareXReadoutGraphWeights.lean)
- [HoareXReadoutInstrument](HoareXReadoutInstrument.lean)
- [HoareXReadoutOutcomes](HoareXReadoutOutcomes.lean)
- [HoareXReadoutPhysicalWeights](HoareXReadoutPhysicalWeights.lean)
- [HoareXReadoutWeights](HoareXReadoutWeights.lean)
- [MzOutcomes](MzOutcomes.lean)
- [OutcomesChain](OutcomesChain.lean)
- [SuccessEventBindings](SuccessEventBindings.lean)
- [TrivialCircuitFailsTheOutcomesColumn](TrivialCircuitFailsTheOutcomesColumn.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
