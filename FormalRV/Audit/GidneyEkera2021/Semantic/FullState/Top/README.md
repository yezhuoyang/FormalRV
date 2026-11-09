# GidneyEkera2021: FullState/Top

[Back to semantic index](../../README.md)

The top-level proof chains the actual parsed statements from initialization to the declared recovery event. A theorem conditional on `requires` still needs those requirements instantiated at the desired benchmark.

`ge2021Ideal`, the program with oblivious carry runways: its eight statements composed through their rows, the top `requires` decoded (and, in `TopRwReqExact`, proved back from the decoded numbers, the factor clauses of Ekerå's offset reduction in
`TopRwFactors`) and the success bound `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`
(`TopRwRecover`); `TopRwFinal.rw_top_semantic` is its `SemanticAt`, the success bound included. The modules read the paper source [GE2021.prog](../../../GE2021.prog). The generic lemmas the top row reuses (the coherent prefix, the composition of the statements, the measuring rows, the decoded factor and period clauses) read no program and are in [SharedGadgets/Semantic/FullState/Top](../../../../SharedGadgets/Semantic/FullState/Top/README.md).

- [Names](Names.lean)
- [Row](Row.lean)
- [TopRwBound](TopRwBound.lean)
- [TopRwChain](TopRwChain.lean)
- [TopRwFactors](TopRwFactors.lean)
- [TopRwFinal](TopRwFinal.lean)
- [TopRwProg](TopRwProg.lean)
- [TopRwRecover](TopRwRecover.lean)
- [TopRwRecoverCompl](TopRwRecoverCompl.lean)
- [TopRwReq](TopRwReq.lean)
- [TopRwReqExact](TopRwReqExact.lean)
- [TopRwTable](TopRwTable.lean)
- [TopRwVec](TopRwVec.lean)
