# GidneyEkera2021: FullState/Runway

[Back to semantic index](../../README.md)

These full-state rows prepare, fold, add, unfold and read carry-runway representations. They track the padded pieces and carry wires through the parsed program. The folded register's virtual word, the pass tables, the contexts of the runway rows and the vector error of the runway modular exponentiation read no program and are in [SharedGadgets/Semantic/FullState/Runway](../../../../SharedGadgets/Semantic/FullState/Runway/README.md).

The bound on the runway approximation is proved for a floor `J0` on the coset index (`dec_cosetJ`,
`mult_cosetJ`, `count_badJ`, `support_symmDiffJ`, `rw_vector_errorJ`): `J0` copies of `N` must exceed
every runway weight, which for `J0 = 1` is GE2021's `hwrap` (the top piece holds at least `cm + 1` bits
of `N`); a short top piece, as at Zhou et al.'s `r_sep = 96`, needs a larger floor, whose low coset
indices count as bad. GE2021's statements are the instances at `J0 = 1`.

The oblivious carry runways: the runway gadgets (`geSubRunway`, `geShiftUp`, `geInsertRunway`, `geInsertRunways`, `gePrepareRunways`, `geFoldOne`, `geUnfoldOne`, `geFoldRunways`, `geUnfoldRunways`, `geCopyFoldedWindow`) with their parsed rows, the virtual word of the folded register, and the bound on the runway approximation. The runway encoding and its decoding (`RwMath`, `RwEnc`, `RwDecode`, `RwPass`, `RwCount`, `RwSupport`, `CxList`) and the register words the rows meet (`RwWords`) are in [Audit/Semantic/Shared/FullState/Runway](../../../../Semantic/Shared/FullState/Runway). Modules form one import chain in checked order; they read the paper source [GE2021.prog](../../../GE2021.prog).

- [Basics](Basics.lean)
- [CopyFolded](CopyFolded.lean)
- [CopyFoldedRow](CopyFoldedRow.lean)
- [CopyFoldedWords](CopyFoldedWords.lean)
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
- [RwEncValue](RwEncValue.lean)
- [RwError](RwError.lean)
- [RwIdeal](RwIdeal.lean)
- [RwRecover](RwRecover.lean)
- [RwVector](RwVector.lean)
- [RwWindow](RwWindow.lean)
- [ShiftUp](ShiftUp.lean)
- [SubRunway](SubRunway.lean)
