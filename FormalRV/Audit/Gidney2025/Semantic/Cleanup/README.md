# Gidney2025: Cleanup

[Back to semantic index](../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

September 28: the measured reverse cells carry relation-class rows (`∀ s < 2 . ∀α`,
`HoareReverseSource.block`, over `HoareRelClassCore`). The naive `∀α` row over all
words is false: two words of different relation classes lose their coherence at the
release. `gidneyFirst`, `gidneyInterior` and `finalCxCascade` carry full-register rows
proved from their gates, and `gidneyForwardProp`'s row is proved from theirs
(`forwardProp_of_rows`).

September 29: `ventCorrectAt` carries a full-register row (`∀ mr ∀α`,
`Σ z α(z) (|z⟩_q[0,dim) ⊗ |mr⟩)` gains `ventSignM(width, mr, tgtBase, tgtStride, z)`),
proved in `HoareVent` from the gadget's gates; `HoareVentFullRow` reads it through the
coherent loop-3 pair's parse.

- [FlagRelease](FlagRelease.lean)
- [HoareForwardCallUse](HoareForwardCallUse.lean)
- [HoareForwardSource](HoareForwardSource.lean)
- [HoareRecordAdmission](HoareRecordAdmission.lean)
- [HoareRecordReuse](HoareRecordReuse.lean)
- [HoareRelClassCore](HoareRelClassCore.lean)
- [HoareReverseCallUse](HoareReverseCallUse.lean)
- [HoareReverseCells](HoareReverseCells.lean)
- [HoareReverseSource](HoareReverseSource.lean)
- [HoareReverseSweep](HoareReverseSweep.lean)
- [HoareVent](HoareVent.lean)
- [HoareVentCancellation](HoareVentCancellation.lean)
- [HoareVentFullRow](HoareVentFullRow.lean)
- [VentCorrect](VentCorrect.lean)
