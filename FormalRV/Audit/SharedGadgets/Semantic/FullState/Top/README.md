# Shared gadgets: FullState/Top

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state row of the library's driver `ge2021Ideal`: its coherent
prefix, the composition of its eight statements, its two measuring rows and the band superposition of the
inverse-QFT output, and the decoded clauses of the runway top `requires`. GidneyEkera2021's `FullState/Top`
states the row on the parse of `GE2021.prog`; Zhou2025's, Jacinto2026's and CainXu2026's top rows use these.

- [Prefix](Prefix.lean): statements 1-4, the coherent prefix (`top_prefix`).
- [TopRwPrefix](TopRwPrefix.lean): statements 1-5 with runways, the prepared cosets and the exponentiation
  (`rw_prefix`).
- [Chain](Chain.lean): the eight statements compose (`TopGeom`, `top_chain`).
- [Measure](Measure.lean): statements 7-8, the two measuring rows (`top_meas`).
- [IqftBand](IqftBand.lean): the inverse-QFT output is a band superposition (`iqftState_bandSup`).
- [Final](Final.lean): the helper quantities of the top row (`topMR`, `topNZ`).
- [Bridge](Bridge.lean): the rows' modular-exponentiation output is the reference family (`top_word_actual`).
- [TopRwFactors](TopRwFactors.lean): the factor clauses of Ekerå's offset reduction, decoded
  (`factorization_of_fieldsD`).
- [TopRwReq](TopRwReq.lean), [TopRwReqExact](TopRwReqExact.lean): the runway top `requires`, decoded and encoded
  (`RwTopReq`, `clause_of_period_guard`).
- [TopRwTable](TopRwTable.lean): the arguments and body of the table define `geTableValue` (`tableBodyS`).
- [TopRwProg](TopRwProg.lean): the runway top program's address bands (`topA0R`, `topA1R`).
- [Recycled](Recycled/README.md): the drivers that read the exponent window by window on recycled wires.
