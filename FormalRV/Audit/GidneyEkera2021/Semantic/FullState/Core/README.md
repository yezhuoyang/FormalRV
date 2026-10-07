# GidneyEkera2021: FullState/Core

[Back to semantic index](../../README.md)

The full-state framework interprets a parsed row as an action on the whole quantum state, including untouched registers. It supplies the frame and composition rules used by the paper-specific proof.

Generic full-state machinery: word actions of parsed rows (`WordContract`), fair records and superposition traces (`Half`), the record-index binder (`Binder`), basis rows of measuring leaves (`BasisRow`). Modules form one import chain in checked order; they read the paper source [GE2021.prog](../../../GE2021.prog).

- [BasisRow](BasisRow.lean)
- [Binder](Binder.lean)
- [Half](Half.lean)
- [ParityRelease](ParityRelease.lean)
- [WordContract](WordContract.lean)
