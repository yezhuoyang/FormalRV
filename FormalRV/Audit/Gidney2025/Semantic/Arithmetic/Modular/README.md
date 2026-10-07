# Gidney2025 · Modular arithmetic and comparison

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Connect subtraction, borrow flags, conditional add-back and comparison to coherent source assertions. Record branches and retained spectator state are part of the contract.

**Example.** Modulo 7, 2−5 first borrows; adding 7 back gives 4. Clearing the borrow without leaving an input-dependent phase is a separate quantum obligation.

<details>
<summary>Proof modules (46)</summary>

- [HoareCompareCoherent](HoareCompareCoherent.lean)
- [HoareCompareCoherentUse](HoareCompareCoherentUse.lean)
- [HoareCompareConsume](HoareCompareConsume.lean)
- [HoareCompareContract](HoareCompareContract.lean)
- [HoareCompareInput](HoareCompareInput.lean)
- [HoareCompareInverse](HoareCompareInverse.lean)
- [HoareComparePlacement](HoareComparePlacement.lean)
- [HoareCompareRelease](HoareCompareRelease.lean)
- [HoareCompareSource](HoareCompareSource.lean)
- [HoareCompareSweep](HoareCompareSweep.lean)
- [HoareCompareWriters](HoareCompareWriters.lean)
- [HoareConditionalAddPlacement](HoareConditionalAddPlacement.lean)
- [HoareConditionalAddSourcePlacement](HoareConditionalAddSourcePlacement.lean)
- [HoareModAddBackBasis](HoareModAddBackBasis.lean)
- [HoareModAddBackBasisLabels](HoareModAddBackBasisLabels.lean)
- [HoareModAddBackBasisPlaced](HoareModAddBackBasisPlaced.lean)
- [HoareModAddBackBranches](HoareModAddBackBranches.lean)
- [HoareModAddBackChain](HoareModAddBackChain.lean)
- [HoareModAddBackChannel](HoareModAddBackChannel.lean)
- [HoareModAddBackCoherentTail](HoareModAddBackCoherentTail.lean)
- [HoareModAddBackCondition](HoareModAddBackCondition.lean)
- [HoareModAddBackConditional](HoareModAddBackConditional.lean)
- [HoareModAddBackDelta](HoareModAddBackDelta.lean)
- [HoareModAddBackEnvelope](HoareModAddBackEnvelope.lean)
- [HoareModAddBackFamily](HoareModAddBackFamily.lean)
- [HoareModAddBackFootprint](HoareModAddBackFootprint.lean)
- [HoareModAddBackLabels](HoareModAddBackLabels.lean)
- [HoareModAddBackPhysical](HoareModAddBackPhysical.lean)
- [HoareModAddBackPlacement](HoareModAddBackPlacement.lean)
- [HoareModAddBackPoststate](HoareModAddBackPoststate.lean)
- [HoareModAddBackPrepared](HoareModAddBackPrepared.lean)
- [HoareModAddBackRecord](HoareModAddBackRecord.lean)
- [HoareModAddBackSource](HoareModAddBackSource.lean)
- [HoareModAddBackSourceCells](HoareModAddBackSourceCells.lean)
- [HoareModAddBackSourceConditional](HoareModAddBackSourceConditional.lean)
- [HoareModAddBackSourceConsume](HoareModAddBackSourceConsume.lean)
- [HoareModAddBackSourceData](HoareModAddBackSourceData.lean)
- [HoareModAddBackSourceSemantic](HoareModAddBackSourceSemantic.lean)
- [HoareModAddBackWriter](HoareModAddBackWriter.lean)
- [HoareModAddSub](HoareModAddSub.lean)
- [HoareModAddSubActionConsume](HoareModAddSubActionConsume.lean)
- [HoareModAddSubCoherent](HoareModAddSubCoherent.lean)
- [HoareModAddSubConsume](HoareModAddSubConsume.lean)
- [HoareModAddSubPlacement](HoareModAddSubPlacement.lean)
- [HoareModularArithmeticFrame](HoareModularArithmeticFrame.lean)
- [ModAddBackRow](ModAddBackRow.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
