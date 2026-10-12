# Gidney2025 · Adaptive Fourier readout

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Connect phase-gradient operations, adaptive measurement records and the final Fourier outcome distribution.

**Example.** A later phase correction depends on earlier measured bits. Its proof must keep those records until the dependent operation consumes them.

[QftReadPhaseKernel](QftReadPhaseKernel.lean) (S2 stage 6): with at least as many gradient bits as data bits the parsed phase `qftReadPhase(w, g, r, x)` is the Fourier kernel `exp(2πi·x·r/2^w)` (`P_kernel`, `ω_P_kernel`); stage `u` contributes `2^(g-1-u)·(r mod 2^(u+1))` (`term_eq`). The record word `r` is the frequency itself, least significant bit in record 0.

[QftReadPhaseBanded](QftReadPhaseBanded.lean) (S2 stage 6, the readout part of theorem T7): for every `g ≥ 1` the parsed phase over `√(2^w)` is an adaptive kernel, `kern w (stageC Q) r x` (`ω_P_eq_kern`); a stage phase moves by at most `2π/2^g` when the gradient is widened (`stageC_gap`), so one readout is within `w·2π/2^g` of the exact Fourier transform as an operator on the data word (`readout_fourier_distLe`), and two readouts in sequence within the sum (`two_readout_dist`).

<details>
<summary>Proof modules (16)</summary>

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
- [QftReadPhaseBanded](QftReadPhaseBanded.lean)
- [QftReadPhaseKernel](QftReadPhaseKernel.lean)
- [QftStageFramed](QftStageFramed.lean)
- [QftStagePairs](QftStagePairs.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
