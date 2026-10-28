# GidneyEkera2021: FullState/Core

[Back to semantic index](../../README.md)

The full-state framework interprets a parsed row as an action on the whole quantum state, including untouched registers. It supplies the frame and composition rules used by the paper-specific proof.

Full-state machinery bound to the paper source: `WordContract` keeps the parsed column and register-define pins of [GE2021.prog](../../../GE2021.prog) (`ceilDiv_value`, `runwaySum_value`, the contexts), fair records and superposition traces (`Half`), the record-index binder (`Binder`), basis rows of measuring leaves (`BasisRow`). The paper-independent word contracts and the parity release are in [Audit/Semantic/Shared/FullState/Core](../../../../Semantic/Shared/FullState/Core), which `WordContract` imports.

- [BasisRow](BasisRow.lean)
- [Binder](Binder.lean)
- [Half](Half.lean)
- [WordContract](WordContract.lean)
