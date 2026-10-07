# GidneyEkera2021: FullState/ModExp

[Back to semantic index](../../README.md)

These rows connect each parsed modular-arithmetic call to the exponentiation loop invariant. The proof composes contracts without replacing the program by a separate ideal implementation.

The multiply-add pass on the folded register, the multiplication and the modular exponentiation (`MulAddRw*`, `MulRw*`, `ModExpRw*`), sequenced by `margLoop`. The modules without the `Rw` suffix hold the lemmas those rows reuse. Modules form one import chain in checked order; they read the paper source [GE2021.prog](../../../GE2021.prog).

- [MarginalLoop](MarginalLoop.lean)
- [ModExpCall](ModExpCall.lean)
- [ModExpRow](ModExpRow.lean)
- [ModExpRwCall](ModExpRwCall.lean)
- [ModExpRwRow](ModExpRwRow.lean)
- [ModExpRwWords](ModExpRwWords.lean)
- [ModExpWords](ModExpWords.lean)
- [MulAddRwCall](MulAddRwCall.lean)
- [MulAddRwCall2](MulAddRwCall2.lean)
- [MulAddRwRow](MulAddRwRow.lean)
- [MulAddRwWords](MulAddRwWords.lean)
- [MulRwCall](MulRwCall.lean)
- [MulRwRow](MulRwRow.lean)
- [MulRwWords](MulRwWords.lean)
- [MultiplicationCall](MultiplicationCall.lean)
- [MultiplicationRow](MultiplicationRow.lean)
- [MultiplicationWords](MultiplicationWords.lean)
- [MultiplyAddCall](MultiplyAddCall.lean)
- [MultiplyAddRow](MultiplyAddRow.lean)
- [MultiplyAddWords](MultiplyAddWords.lean)
