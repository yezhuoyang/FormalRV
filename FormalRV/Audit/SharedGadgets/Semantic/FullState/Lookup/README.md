# Shared gadgets: FullState/Lookup

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state rows of the lookup gadgets: the words each row passes
through, as natural-number maps on the machine word, the geometries and parameter bindings the rows are
stated over, and the measuring-row frames. GidneyEkera2021's `FullState/Lookup` modules of the same names
state the rows on the parse of `GE2021.prog`; CainXu2026's decoded lookup uses `GateFrame`.

- [GateFrame](GateFrame.lean): a leaf's gate tree read as a word map on every word, which can follow rows
  whose records were already forgotten (`gateWordN`, `gate_afterS`).
- [QromFrame](QromFrame.lean): maps that neither read nor write a record band (`BandFrame` and its closure
  rules).
- [QromWords](QromWords.lean): the cells of `unaryQROMSegCoh` as word maps and measuring rows (`ccxN`, `cxN`,
  `ccx_pairAction`).
- [QromChain](QromChain.lean): the words along one level of `unaryQROMSegCoh` (`UQGeom`, `uqPreN`, `uqQN`).
- [QromRow](QromRow.lean): the row expressions of `unaryQROMSegCoh` at every depth (`uqPreE`, `uqQEc`,
  `UQBlock`).
- [MaskedPhase](MaskedPhase.lean): the sign count of the masked grid and the parameters of the masked-phase
  leaves (`mpfCount`, `MpfLk`, `parN`).
- [PowerProduct](PowerProduct.lean): the power-product word of an address and its row words (`ppWordN`,
  `ppPreN`, `ppPostN`, `PPGeom`).
- [PowerProductRelease](PowerProductRelease.lean): the words and geometry of the measuring release row
  (`pprPreN`, `PPRGeom`).
- [UnlookPhaseup](UnlookPhaseup.lean): the phase-up loop's words and its pair phase (`uppQN`, `UPPGeom`,
  `uppQ_pair`).
- [UnlookPhaseupRow](UnlookPhaseupRow.lean): the bindings of the phase-up row (`mppCtx_binds`).
- [UnlookupWords](UnlookupWords.lean): the words along the five rows of `ge2021Unlookup` (`UNLGeom`,
  `unlPreN`, `unlQN`).
- [UnlookupChain](UnlookupChain.lean): those rows in sequence (`unlU1` to `unlU5`, `unl_regions`).
- [UnlookupRow](UnlookupRow.lean): the row expressions of `ge2021Unlookup` (`unlPreE`, `unlQE`, `ReadsAt`).
- [LookupAddWords](LookupAddWords.lean): the words of `gLaRunwayAt` (`laClrN`, `laPreN`, `laQN`).
- [LookupAddIds](LookupAddIds.lean): the words along its three rows (`la_A1`, `la_A2`, `la_sum_eq`).
- [LookupAddChain](LookupAddChain.lean): the three rows in sequence (`la_chainS`, `la_chainV`).
- [LookupAddSupport](LookupAddSupport.lean): the band-frame facts those rows need (`bandFrame_setRegN_on`,
  `gapRest_split2`).
- [LookupAddRow](LookupAddRow.lean): the row expressions of `gLaRunwayAt` (`laPreEc`, `laQEc`, `laBindsN`).
- [LoadedWords](LoadedWords.lean): the words the loaded lookup-add `gLaRwAtLoaded` passes through (`lwS`,
  `lwPreN`, `lwQN`).
- [LoadedCall](LoadedCall.lean): the geometry of `gLaRwAtLoaded` (`LWGeom`, `lw_lay`).
- [LoadedChain](LoadedChain.lean): its five rows in sequence (`lw_chainV`).
- [LoadedRow](LoadedRow.lean): its row expressions (`lwZbE`, `lwPreEc`, `lwQZc`).
