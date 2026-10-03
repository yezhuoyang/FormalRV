# Gidney2025: Readout/Fourier

September 25 continuation: the actual mixed subtraction/readout handoff and
supported-matrix subtraction consumer reuse parsed assertions and shared proofs.
The 21 new helper theorems pass 59 focused checks. Review removed 100 callee-body
bypasses and dependent claims, with no authored specification removed. Whole
parent composition and the final at-least-1/8 outcome remain open. Last verified
Gidney lower bound:19/52; new whole specifications claimed:0.

Current aggregate validation is blocked by another paper's source changes and
build errors. The component build includes every changed Lean module and excludes
two untouched modules with those failing external dependencies. See the latest
semantic gap map for exact scope, evidence and pending census; do not infer a
whole-paper result from the older entries below.

[Back to semantic index](../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

- [HoareQftAdmission](HoareQftAdmission.lean)
- [HoareQftMeasureLowering](HoareQftMeasureLowering.lean)
- [HoareQftMeasureRow](HoareQftMeasureRow.lean): complete parsed measurement
  assertion, including the declared record origin and probability-one outcome.
- [HoareQftMeasureState](HoareQftMeasureState.lean)
- [HoareQftMeasureSteps](HoareQftMeasureSteps.lean)
- [HoareQftMeasureValues](HoareQftMeasureValues.lean)
- [HoareQftStageContract](HoareQftStageContract.lean): parsed stage assertion
  proved at its declaration-derived record origin, reusing its channel proof.
- [QftFramedFamily](QftFramedFamily.lean)
- [QftFramedLabels](QftFramedLabels.lean)
- [QftFramedParse](QftFramedParse.lean)
- [QftFramedRow](QftFramedRow.lean)
- [QftFramedRun](QftFramedRun.lean)
- [QftFramedTrip](QftFramedTrip.lean)
- [QftStageFramed](QftStageFramed.lean)
- [QftStagePairs](QftStagePairs.lean)
