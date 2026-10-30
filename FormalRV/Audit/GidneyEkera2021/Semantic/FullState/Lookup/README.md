# GidneyEkera2021: FullState/Lookup

[Back to semantic index](../../README.md)

These full-state rows compose lookup, measured phase correction and cleanup. They preserve the address superposition and its correlations with other registers.

Masked phases, power products and releases, the unlookup phase-up and unlookup (with their fair-record outcomes), the unary QROM and the two lookup-adds; `LoadedWordsRw` to `LoadedCall2Rw` prove `gLaRwAtLoaded` reading its multiplicand window from the folded register. The modules read the paper source [GE2021.prog](../../../GE2021.prog). The words these rows pass through, their geometries and row expressions, and the gate and band frames (`GateFrame`, `QromFrame`, which CainXu2026's decoded lookup uses), read no program and are in [SharedGadgets/Semantic/FullState/Lookup](../../../../SharedGadgets/Semantic/FullState/Lookup/README.md).

- [LoadedCall2Rw](LoadedCall2Rw.lean)
- [LoadedCallRw](LoadedCallRw.lean)
- [LoadedChainRw](LoadedChainRw.lean)
- [LoadedRow](LoadedRow.lean)
- [LoadedRowRw](LoadedRowRw.lean)
- [LoadedWordsRw](LoadedWordsRw.lean)
- [LookupAddCall](LookupAddCall.lean)
- [LookupAddRow](LookupAddRow.lean)
- [LookupAddSupport](LookupAddSupport.lean)
- [MaskedPhase](MaskedPhase.lean)
- [Positions](Positions.lean)
- [PowerProduct](PowerProduct.lean)
- [PowerProductRelease](PowerProductRelease.lean)
- [QromRow](QromRow.lean)
- [QromStep](QromStep.lean)
- [UnlookPhaseup](UnlookPhaseup.lean)
- [UnlookPhaseupRow](UnlookPhaseupRow.lean)
- [UnlookPhaseupSemantic](UnlookPhaseupSemantic.lean)
- [Unlookup](Unlookup.lean)
- [UnlookupChain](UnlookupChain.lean)
- [UnlookupRow](UnlookupRow.lean)
- [UnlookupSemantic](UnlookupSemantic.lean)
