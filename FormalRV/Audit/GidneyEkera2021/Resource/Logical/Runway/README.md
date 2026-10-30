# GidneyEkera2021: Logical/Runway

[Back to resource index](../../README.md)

These proofs count the padded, piecewise arithmetic used by carry runways. Window ceilings and the number of pieces are part of the count, rather than continuous approximations.

The resource columns of the runway gadgets, of the four chain gadgets that run on the folded register (`gLaRwAtLoaded`, `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`, `gModExpIdealLoaded`) and of the program `ge2021Ideal`. Each column elaborates the parsed call to a cost and evaluates the parsed `resource` line to that cost.

The cost functions of the columns, which read no program (`foldAllCost`, `laRwCost`, `maRwCost`, `mulRwCost`,
`prepRwCost`, `toffPrepN` and their parts), are in
[SharedGadgets/Resource/Logical/Runway](../../../../SharedGadgets/Resource/Logical/Runway/README.md).

- [CopyFoldedColumn](CopyFoldedColumn.lean)
- [FoldColumns](FoldColumns.lean)
- [LoadedAddColumn](LoadedAddColumn.lean)
- [ModExpColumn](ModExpColumn.lean)
- [MultiplicationColumn](MultiplicationColumn.lean)
- [MultiplyAddColumn](MultiplyAddColumn.lean)
- [PrepareColumns](PrepareColumns.lean)
- [StepColumns](StepColumns.lean)
- [TopColumn](TopColumn.lean)
