# GidneyEkera2021: Preparation

[Back to semantic index](../README.md)

Preparation establishes the encoded input and clean workspace expected by arithmetic. A later theorem about a prepared coset must be connected to the actual preparation from zero.

**Example:** a prepared superposition needs the right amplitudes and phases; listing its possible integer values is insufficient.

The numeric input conditions of the preparation proof (`HoarePreparationRequires`), the `Nat` model `xorBitAtN` of the header define `xorBitAt` and its bit lemmas are in [SharedGadgets/Semantic/Preparation](../../../SharedGadgets/Semantic/Preparation/README.md); `CopyWindow` builds the `copyWindowTo` model on it.

- [CopyWindow](CopyWindow.lean)
- [CosetPrep](CosetPrep.lean)
- [HoareCoherentPrepRows](HoareCoherentPrepRows.lean)
- [HoareCopyWindow](HoareCopyWindow.lean)
- [HoareInitialState](HoareInitialState.lean)
- [HoareLoadedPreparation](HoareLoadedPreparation.lean)
- [HoareModExpPreparationHandoff](HoareModExpPreparationHandoff.lean)
