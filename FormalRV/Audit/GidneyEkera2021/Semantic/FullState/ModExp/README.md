# GidneyEkera2021: FullState/ModExp

[Back to semantic index](../../README.md)

These rows connect each parsed modular-arithmetic call to the exponentiation loop invariant. The proof composes contracts without replacing the program by a separate ideal implementation.

The multiply-add pass on the folded register, the multiplication and the modular exponentiation (`MulAddRw*`, `MulRw*`, `ModExpRw*`), sequenced by `margLoop`. The modules without the `Rw` suffix hold the lemmas those rows reuse. The modules read the paper source [GE2021.prog](../../../GE2021.prog); the words, geometries and row expressions of these rows and the loop rule `margLoop` read no program and are in [SharedGadgets/Semantic/FullState/ModExp](../../../../SharedGadgets/Semantic/FullState/ModExp/README.md).

- [ModExpRow](ModExpRow.lean)
- [ModExpRwCall](ModExpRwCall.lean)
- [ModExpRwRow](ModExpRwRow.lean)
- [ModExpRwWords](ModExpRwWords.lean)
- [MulAddRwCall](MulAddRwCall.lean)
- [MulAddRwCall2](MulAddRwCall2.lean)
- [MulAddRwRow](MulAddRwRow.lean)
- [MulAddRwWords](MulAddRwWords.lean)
- [MulRwCall](MulRwCall.lean)
- [MulRwRow](MulRwRow.lean)
- [MulRwWords](MulRwWords.lean)
- [MultiplicationRow](MultiplicationRow.lean)
- [MultiplyAddRow](MultiplyAddRow.lean)
