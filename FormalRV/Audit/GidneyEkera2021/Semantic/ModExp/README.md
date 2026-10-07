# GidneyEkera2021: ModExp

[Back to semantic index](../README.md)

The modular-exponentiation chain composes lookup-additions, multiplication and inverse cleanup across exponent windows.

**Reading example:** processing a window with value `j` updates the accumulated residue by its selected power. The loop invariant states which exponent prefix has already been applied.

- [HoareLoadedArithmetic](HoareLoadedArithmetic.lean)
- [HoareLoadedComposition](HoareLoadedComposition.lean)
- [HoareLoadedLoop](HoareLoadedLoop.lean)
- [HoareLoadedModExp](HoareLoadedModExp.lean)
- [HoareLoadedModExpContractUse](HoareLoadedModExpContractUse.lean)
- [HoareLoadedModExpDischarge](HoareLoadedModExpDischarge.lean)
- [HoareLoadedModExpWriters](HoareLoadedModExpWriters.lean)
- [HoareLoadedMulRow](HoareLoadedMulRow.lean)
- [HoareLoadedNormalization](HoareLoadedNormalization.lean)
- [HoareLoadedPass](HoareLoadedPass.lean)
- [HoareLoadedPassError](HoareLoadedPassError.lean)
- [HoareLoadedPassRow](HoareLoadedPassRow.lean)
- [HoareLoadedStateAction](HoareLoadedStateAction.lean)
- [HoareLoadedStateSource](HoareLoadedStateSource.lean)
- [HoareLoadedStateValue](HoareLoadedStateValue.lean)
- [HoareLoadedSupport](HoareLoadedSupport.lean)
- [HoareModExpError](HoareModExpError.lean)
- [HoareModExpSupport](HoareModExpSupport.lean)
- [HoarePassResidue](HoarePassResidue.lean)
- [HoareSourceLayoutValue](HoareSourceLayoutValue.lean)
- [HoareSourceSemantic](HoareSourceSemantic.lean)
