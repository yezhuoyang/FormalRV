# Gidney2025 · Measured graph states

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Describe a lookup output as a graph of its retained address, then sum the readout branches without discarding their relative phases.

**Example.** Measuring the output f(x) in X gives a branch sign (−1)^(r·f(x)); a correction with the same sign restores the retained address state.

<details>
<summary>Proof modules (21)</summary>

- [HoareReadoutGraphAssertions](HoareReadoutGraphAssertions.lean)
- [HoareReadoutGraphBasis](HoareReadoutGraphBasis.lean)
- [HoareReadoutGraphCaller](HoareReadoutGraphCaller.lean)
- [HoareReadoutGraphCells](HoareReadoutGraphCells.lean)
- [HoareReadoutGraphChannel](HoareReadoutGraphChannel.lean)
- [HoareReadoutGraphConsume](HoareReadoutGraphConsume.lean)
- [HoareReadoutGraphDensity](HoareReadoutGraphDensity.lean)
- [HoareReadoutGraphFamily](HoareReadoutGraphFamily.lean)
- [HoareReadoutGraphInsertion](HoareReadoutGraphInsertion.lean)
- [HoareReadoutGraphLabels](HoareReadoutGraphLabels.lean)
- [HoareReadoutGraphLegacy](HoareReadoutGraphLegacy.lean)
- [HoareReadoutGraphMask](HoareReadoutGraphMask.lean)
- [HoareReadoutGraphOutcomeConsume](HoareReadoutGraphOutcomeConsume.lean)
- [HoareReadoutGraphPhase](HoareReadoutGraphPhase.lean)
- [HoareReadoutGraphReindex](HoareReadoutGraphReindex.lean)
- [HoareReadoutGraphSemantic](HoareReadoutGraphSemantic.lean)
- [HoareReadoutGraphSource](HoareReadoutGraphSource.lean)
- [HoareReadoutGraphSupport](HoareReadoutGraphSupport.lean)
- [HoareReadoutGraphSyntax](HoareReadoutGraphSyntax.lean)
- [HoareReadoutGraphTransport](HoareReadoutGraphTransport.lean)
- [HoareReadoutGraphValues](HoareReadoutGraphValues.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
