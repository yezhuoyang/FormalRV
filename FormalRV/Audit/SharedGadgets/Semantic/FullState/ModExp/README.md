# Shared gadgets: FullState/ModExp

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state rows of the multiply-add pass, the multiplication and the
modular exponentiation: their words, geometries and row expressions, and the loop rule `margLoop` that
sequences measuring rows with consecutive record bands. GidneyEkera2021's `FullState/ModExp` modules of the
same names state the rows on the parse of `GE2021.prog`.

- [MarginalLoop](MarginalLoop.lean): a loop of measuring rows with consecutive record bands (`margLoopFrom`,
  `margLoop`).
- [MultiplyAddWords](MultiplyAddWords.lean): the words of one `gMultiplyAddRwLoaded` pass (`maClrN`, `maPreN`,
  `maQN`, `MALay`).
- [MultiplyAddCall](MultiplyAddCall.lean): its geometry and offsets (`MAGeom`, `ma_lay`, `maO_value`).
- [MultiplyAddRow](MultiplyAddRow.lean): its row expressions (`maPreEc`, `maQEc`, `maBindsC`).
- [MulAddRwWords](MulAddRwWords.lean): the words of one runway multiply-add pass (`mrClrN`, `mrPreN`).
- [MultiplicationWords](MultiplicationWords.lean): the words of the two passes of `gMultiplicationRwLoaded`
  (`mulQN`, `MulLay`, `mul_final`).
- [MultiplicationCall](MultiplicationCall.lean): its geometry (`MulGeom`, `mul_lay`).
- [MultiplicationRow](MultiplicationRow.lean): its row expressions (`mulPreEc`, `mulQEc`, `mulBinds`).
- [MulRwWords](MulRwWords.lean), [MulRwCall](MulRwCall.lean), [MulRwRow](MulRwRow.lean): the words, geometry
  `RMGeom` and bindings `rmBinds` of the runway multiplication.
- [ModExpWords](ModExpWords.lean): the words of the `gModExpIdealLoaded` multiplication loop (`meStN`, `meQN`,
  `MELay`, `me_final`).
- [ModExpCall](ModExpCall.lean): its geometry (`MEGeom`, `me_lay`).
- [ModExpRow](ModExpRow.lean): its row expressions (`mePreEc`, `meQEc`, `meBuild`).
