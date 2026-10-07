# Gidney2025 · Adaptive Fourier readout

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Connect phase-gradient operations, adaptive measurement records and the final Fourier outcome distribution.

**Example.** A later phase correction depends on earlier measured bits. Its proof must keep those records until the dependent operation consumes them.

<details>
<summary>Proof modules (15)</summary>

- [HoareQftAdmission](HoareQftAdmission.lean)
- [HoareQftMeasureLowering](HoareQftMeasureLowering.lean)
- [HoareQftMeasureRow](HoareQftMeasureRow.lean)
- [HoareQftMeasureState](HoareQftMeasureState.lean)
- [HoareQftMeasureSteps](HoareQftMeasureSteps.lean)
- [HoareQftMeasureValues](HoareQftMeasureValues.lean)
- [HoareQftStageContract](HoareQftStageContract.lean)
- [QftFramedFamily](QftFramedFamily.lean)
- [QftFramedLabels](QftFramedLabels.lean)
- [QftFramedParse](QftFramedParse.lean)
- [QftFramedRow](QftFramedRow.lean)
- [QftFramedRun](QftFramedRun.lean)
- [QftFramedTrip](QftFramedTrip.lean)
- [QftStageFramed](QftStageFramed.lean)
- [QftStagePairs](QftStagePairs.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
