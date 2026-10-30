# Shared gadgets: FullState/Readout

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state rows of the readout: the inverse QFT as a fold of read rows
and its specification text for any define table, and the commands, geometries and actions of the measuring
readout rows. GidneyEkera2021's `FullState/Readout` modules of the same names state the rows on the parse of
`GE2021.prog`; CainXu2026's readout rows use them for its own calls.

- [IdealIQFTFold](IdealIQFTFold.lean): the ideal inverse QFT as a fold of read rows (`ladder_fold`,
  `iqrOut_eq_ladOut`).
- [IdealIQFTRead](IdealIQFTRead.lean): one read row for any gadget and define table (`IQRLk`, `ladderLen_value`,
  `coefE`).
- [IdealIQFTSpec](IdealIQFTSpec.lean): the inverse QFT's full-state row for any define table (`IQFTPar`,
  `iqftQk`).
- [IdealIQFTBitSpec](IdealIQFTBitSpec.lean): the specification text of `gIdealIQFT` for any define table
  (`IQFTParS`, `iqftState_bit`).
- [ExpMeasureRow](ExpMeasureRow.lean): the command, geometry and action of `gExpAllMeasure` (`emCom`, `EMGeom`,
  `em_action`).
- [ExpMeasureSemantic](ExpMeasureSemantic.lean): the read probability of its record band (`bandReadsProb_word`).
- [ReadoutRow](ReadoutRow.lean): the command, geometry and action of `readout` (`ROGeom`, `ro_action`).
