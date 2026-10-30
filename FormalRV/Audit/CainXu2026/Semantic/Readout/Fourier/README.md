# CainXu2026: Readout/Fourier

[Back to semantic index](../../README.md)

Fourier/readout lemmas connect the implemented transform and measurement to the reference distribution. They keep the readout event separate from the arithmetic relation that produced the state.

**Example:** equal output probabilities can justify a measurement interface even when the intermediate circuits differ.

- [HoareFourierReference](HoareFourierReference.lean)
- [HoareIQFT](HoareIQFT.lean)
- [HoareIQFTAdmission](HoareIQFTAdmission.lean)
- [HoareIQFTContract](HoareIQFTContract.lean)
- [HoareIQFTRequires](HoareIQFTRequires.lean)
- [HoareModExpIQFT](HoareModExpIQFT.lean)
- [HoareStraddledRecoverBound](HoareStraddledRecoverBound.lean)
- [HoareStraddledRecoverBound](HoareStraddledRecoverBound.lean): the straddled windows' reference
  is the two-coset input with Ekerå's short logarithm `(p − 1)/2 + (q − 1)/2 − 2^m`
  (`arithmetic_reference_eq_cosetKetS`); the per-bit inverse QFT reads a recoverable outcome with
  probability at least `1 − ehTail − 2^{−B}` (`pure_iqft_selected_ge_recoverableS`)
