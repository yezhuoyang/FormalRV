# Shared gadgets: Readout/Fourier

[Back to the shared gadgets' semantic index](../../README.md)

The inverse quantum Fourier transform of the readout, as commands and matrices, and its output on the coset
states, with no parse in them.

- [IdealIQFTRead](IdealIQFTRead.lean): one trip of the semi-classical inverse QFT `gIdealIQFTRead` as a command
  and a matrix (`iqrCom`, `iqrMat`, `iqr_acts`, `IQRParamsAt`).
- [ChainIdealIQFT](ChainIdealIQFT.lean): the `gIdealIQFT` loop as two inverse-QFT ladders (`giqftCom`,
  `giqftMat`, `giqft_ladders_over`).
- [HoareIQFTIsometry](HoareIQFTIsometry.lean): the inverse-QFT matrix is an isometry (`giqftMat_isometry`).
- [HoareModularIQFT](HoareModularIQFT.lean): the matrix on coherent inputs with untouched backgrounds
  (`parsed_matrix_uniform_fourier`).
- [HoareCosetIQFT](HoareCosetIQFT.lean): the Born probabilities of the ideal modular Fourier state over two cosets
  (`parsed_iqft_coset_probability`).
- [HoareIQFTPureBound](HoareIQFTPureBound.lean): the good-pair bound of the pure readout state
  (`pure_iqft_selected_ge_sixteenth`).
