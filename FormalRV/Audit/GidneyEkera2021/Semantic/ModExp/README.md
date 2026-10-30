# GidneyEkera2021: ModExp

[Back to semantic index](../README.md)

The modular-exponentiation chain composes lookup-additions, multiplication and inverse cleanup across exponent windows.

**Reading example:** processing a window with value `j` updates the accumulated residue by its selected power. The loop invariant states which exponent prefix has already been applied.

The loaded lookup/add cell's data action, its pass invariant, support and normalization facts, the finite-register state recurrence of the loaded contracts, the pass residue and the support and vector error of the loop, which read no program, are in [SharedGadgets/Semantic/ModExp](../../../SharedGadgets/Semantic/ModExp/README.md); the modules here bind them to the parsed rows of `GE2021.prog`.

- [HoareLoadedModExpWriters](HoareLoadedModExpWriters.lean)
- [HoareLoadedMulRow](HoareLoadedMulRow.lean)
- [HoareLoadedPassRow](HoareLoadedPassRow.lean)
- [HoareSourceLayoutValue](HoareSourceLayoutValue.lean)
- [HoareSourceSemantic](HoareSourceSemantic.lean)
