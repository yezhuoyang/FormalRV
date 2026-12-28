# Shared gadgets: FullState/Arithmetic

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state rows of the arithmetic gadgets: gate bit lemmas, the parameter
bindings and geometries the rows are stated over, and their register words. GidneyEkera2021's
`FullState/Arithmetic` modules of the same names state the rows on the parse of `GE2021.prog`.

- [Cascade](Cascade.lean): a `CX` gate on basis words (`cx_gate_bits`).
- [ConstAdd](ConstAdd.lean): the bindings of `addConstInto` (`aciBinds`).
- [HoldCtrl](HoldCtrl.lean): an `X` gate on basis words (`x_gate_bits`, `x_gate_set`).
- [MajChain](MajChain.lean): the parameter context `ChainCtx` of the majority chain and its register word
  (`ChainCtx.word`).
- [MulAcc](MulAcc.lean): the geometries `MacGeom`, `MaclGeom` of `mulAccConst` and `mulAccConstLow`.
- [MulFromLow](MulFromLow.lean): the geometry `MflGeom`, bindings `mflBinds` and prepared word `mulPrepN` of
  `mulFromLowConst`.
- [PrepConst](PrepConst.lean): the bit lemmas of the constant preparation (`xor_pow_lt`, `bitN_mul_bit`).
- [RunwayAdd](RunwayAdd.lean): the cleared runway word of `gRunwayAdd` (`rwClearN`, `rwClear_lt`).
