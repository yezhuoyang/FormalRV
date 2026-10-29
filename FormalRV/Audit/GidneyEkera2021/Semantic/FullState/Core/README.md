# GidneyEkera2021: FullState/Core

[Back to semantic index](../../README.md)

The full-state framework interprets a parsed row as an action on the whole quantum state, including untouched registers. It supplies the frame and composition rules used by the paper-specific proof.

Full-state machinery of the paper's proof: fair records and superposition traces (`Half`), the record-index binder (`Binder`), basis rows of measuring leaves (`BasisRow`). The word contracts of the shared gadgets' rows (pair actions on admitted words, the register words, the define pins `ceilDiv_value` and `runwaySum_value`, `MargAction.of_pair`) are in [SharedGadgets/Semantic/FullState/Core](../../../../SharedGadgets/Semantic/FullState/Core/README.md); the paper-independent word contracts and the parity release are in [Audit/Semantic/Shared/FullState/Core](../../../../Semantic/Shared/FullState/Core).

- [BasisRow](BasisRow.lean)
- [Binder](Binder.lean)
- [Half](Half.lean)
