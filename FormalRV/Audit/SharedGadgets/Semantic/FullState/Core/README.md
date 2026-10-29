# Shared gadgets: FullState/Core

[Back to the shared gadgets' semantic index](../../README.md)

Whole-machine word contracts of the shared gadgets' full-state rows. A row that names every wire pins the exact
action of its command on the admitted words: `pairAction_of_block` extracts that action from the parsed row,
`block_of_pairAction` states a proved action as the row, and `PairAction.seq`/`range`/`rangeOn` compose callees
without looking inside them. The module also holds the register words and size defines of the library's header
(`setReg_value`, `ceilDiv_value`, `runwaySum_value`), the measuring-row contract `MargAction.of_pair` and the bit
helpers of the measuring parents. The paper-independent contracts it builds on are in
[Audit/Semantic/Shared/FullState/Core](../../../../Semantic/Shared/FullState/Core).

- [WordContract](WordContract.lean)
