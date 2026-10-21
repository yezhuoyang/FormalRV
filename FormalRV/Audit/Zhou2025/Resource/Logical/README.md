# Zhou et al. 2025: logical resource proofs

[Back to resource findings](../README.md)

| Module | Statement |
|---|---|
| [ToffoliCount.lean](ToffoliCount.lean) | The parsed driver `zhRecycled(cb)` elaborates and prices to `zhCost` at every parameter point, using GE2021's pricing lemmas for the imported gadgets (`zhRecycled_elab_cost`). Its Toffoli field is the source's `define`s, `2·toffPrep + numMults·2·(numWinMul·toffLookupAdd + foldPair)` (`zhCost_toff`), and at Table II's point it is 6,902,206,416 (`zhou_toffoli_at_table_two`). |
| [PaperModel.lean](PaperModel.lean) | Rational arithmetic on the paper's stated values and on Gidney–Ekerå's printed accounting (`FormalRV/Arithmetic/Windowed/WindowedCostModel.lean`, parametric form): the stated lookup-additions already need more than the stated CCZ count; the printed accounting at Table II is 145016694784/27 ≈ 5.371 × 10⁹; at the stated per-CCZ error both exceed the 5% budget; the runtime and addition-time arithmetic. |

These count gate applications of the logical source as written. They are not a count of magic
states consumed by a compiled schedule, of the paper's transversal implementation, or a physical
estimate.
