# GidneyEkera2021: FullState/Runway

[Back to semantic index](../../README.md)

These full-state rows prepare, fold, add, unfold and read carry-runway representations. They track the padded pieces and carry wires through the parsed program.

The oblivious carry runways: the runway encoding and its decoding, the runway gadgets (`geSubRunway`, `geShiftUp`, `geInsertRunway`, `geInsertRunways`, `gePrepareRunways`, `geFoldOne`, `geUnfoldOne`, `geFoldRunways`, `geUnfoldRunways`, `geCopyFoldedWindow`) with their parsed rows, the virtual word of the folded register, and the bound on the runway approximation. Modules form one import chain in checked order; they read the paper source [GE2021.prog](../../../GE2021.prog).

- [Basics](Basics.lean)
- [CopyFolded](CopyFolded.lean)
- [CopyFoldedRow](CopyFoldedRow.lean)
- [CopyFoldedWords](CopyFoldedWords.lean)
- [CxList](CxList.lean)
- [FoldOne](FoldOne.lean)
- [FoldRunways](FoldRunways.lean)
- [FoldRunwaysCall](FoldRunwaysCall.lean)
- [FoldRunwaysRow](FoldRunwaysRow.lean)
- [InsertRunway](InsertRunway.lean)
- [InsertRunwayRow](InsertRunwayRow.lean)
- [InsertRunways](InsertRunways.lean)
- [PairAfter](PairAfter.lean)
- [PrepareRunways](PrepareRunways.lean)
- [PrepareRunwaysRow](PrepareRunwaysRow.lean)
- [RwCount](RwCount.lean)
- [RwDecode](RwDecode.lean)
- [RwEnc](RwEnc.lean)
- [RwEncValue](RwEncValue.lean)
- [RwError](RwError.lean)
- [RwIdeal](RwIdeal.lean)
- [RwMath](RwMath.lean)
- [RwPass](RwPass.lean)
- [RwRecover](RwRecover.lean)
- [RwSupport](RwSupport.lean)
- [RwTable](RwTable.lean)
- [RwVector](RwVector.lean)
- [RwVirtual](RwVirtual.lean)
- [RwWindow](RwWindow.lean)
- [ShiftUp](ShiftUp.lean)
- [SubRunway](SubRunway.lean)
