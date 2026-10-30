# Shared gadgets: FullState/Runway

[Back to the shared gadgets' semantic index](../../README.md)

The program-independent parts of the full-state rows of the runway gadgets: the folded register's virtual word
and windows, the pass tables, the parameter contexts of the runway rows, and the error of the runway modular
exponentiation against the ideal coset family. The runway encoding itself is in
[Audit/Semantic/Shared/FullState/Runway](../../../../Semantic/Shared/FullState/Runway); GidneyEkera2021's
`FullState/Runway` modules state the rows on the parse of `GE2021.prog`.

- [RwVirtual](RwVirtual.lean): the virtual word of a folded register decodes it (`vwWordN_one`, `bitN_vwWord`,
  `fold_carry`).
- [RwWindow](RwWindow.lean): a window of the folded register is the source define's window (`bitN_congr`).
- [RwTable](RwTable.lean): the pass tables sum to the factor times the decoded source (`table_sum_rw`).
- [RwVector](RwVector.lean): the vector error of the runway modular exponentiation (`rresN`, `rres_succ`).
- [RwError](RwError.lean): it stays near the ideal coset family (`idealT`, `ideal_step_good`).
- [PrepareRunways](PrepareRunways.lean), [PrepareRunwaysRow](PrepareRunwaysRow.lean): the words, geometry and
  context of `gePrepareRunways` (`prZ0N`, `prOutN`, `PrGeom`, `PrLk`).
- [InsertRunwayRow](InsertRunwayRow.lean), [InsertRunways](InsertRunways.lean): the contexts of `geInsertRunway`
  and `geInsertRunways` (`InsLk`, `IrLk`).
- [FoldRunwaysCall](FoldRunwaysCall.lean): the context of `geFoldRunways` and `geUnfoldRunways` (`FaLk`).
