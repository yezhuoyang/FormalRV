# Shared gadgets: Resource/Logical/Runway

[Back to the shared gadgets' resource index](../../README.md)

The costs of the runway gadgets (namespace `FormalRV.Audit.SharedGadgets.Runway`).

- [CopyFoldedColumn](CopyFoldedColumn.lean): the trip count of copying a window of the folded register
  (`cfTrips`, `cfTrips_eq`).
- [FoldColumns](FoldColumns.lean): folding and unfolding all runways (`foldAllCost`, `unfoldAllCost`).
- [LoadedAddColumn](LoadedAddColumn.lean): the loaded lookup-addition with a folded window (`laRwCost`).
- [MultiplyAddColumn](MultiplyAddColumn.lean): one multiplication pass with folded runways (`laSumCost`,
  `maRwCost`, `maCliffN`, `maRwCost_fields`).
- [MultiplicationColumn](MultiplicationColumn.lean): a two-pass multiplication (`mulRwCost`, `pairCliffN`,
  `mulRwCost_fields`).
- [PrepareColumns](PrepareColumns.lean): inserting the runways and preparing a runway register (`rsInsW`,
  `insAllCost`, `prepRwCost`).
- [TopColumn](TopColumn.lean): the Toffoli count of the top-level preparation (`toffPrepN`).
