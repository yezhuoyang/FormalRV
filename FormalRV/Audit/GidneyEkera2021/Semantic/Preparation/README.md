# GidneyEkera2021: Preparation

[Back to semantic index](../README.md)

Preparation establishes the encoded input and clean workspace expected by arithmetic. A later theorem about a prepared coset must be connected to the actual preparation from zero.

**Example:** a prepared superposition needs the right amplitudes and phases; listing its possible integer values is insufficient.

The numeric input conditions of the preparation proof (`HoarePreparationRequires`), the `Nat` models `xorBitAtN` and `copyWindowN` of the header define `xorBitAt` and of `copyWindowTo`, the prepared two-coset vector and its hand-off to the modular-exponentiation row, which read no program, are in [SharedGadgets/Semantic/Preparation](../../../SharedGadgets/Semantic/Preparation/README.md); the modules here bind them to the parsed gadgets.

- [CopyWindow](CopyWindow.lean)
- [CosetPrep](CosetPrep.lean)
- [HoareCoherentPrepRows](HoareCoherentPrepRows.lean)
- [HoareCopyWindow](HoareCopyWindow.lean)
- [HoareInitialState](HoareInitialState.lean)
