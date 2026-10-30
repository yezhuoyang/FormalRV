# GidneyEkera2021: Readout/Fourier

[Back to semantic index](../../README.md)

Fourier/readout lemmas connect the implemented transform and measurement to the reference distribution. They keep the readout event separate from the arithmetic relation that produced the state.

**Example:** equal output probabilities can justify a measurement interface even when the intermediate circuits differ.

The inverse-QFT commands and matrices (`iqrCom`, `giqftCom`, `giqftMat`), their isometry and their output on the
coset states, which read no program, are in
[SharedGadgets/Semantic/Readout/Fourier](../../../../SharedGadgets/Semantic/Readout/Fourier/README.md); the modules
here bind them to the parsed `gIdealIQFT` and `gIdealIQFTRead`.

- [ChainIdealIQFT](ChainIdealIQFT.lean)
- [HoareIQFTPureBound](HoareIQFTPureBound.lean)
- [HoareIQFTRead](HoareIQFTRead.lean)
- [HoareIQFTRecoverBound](HoareIQFTRecoverBound.lean)
- [IdealIQFTRead](IdealIQFTRead.lean)
