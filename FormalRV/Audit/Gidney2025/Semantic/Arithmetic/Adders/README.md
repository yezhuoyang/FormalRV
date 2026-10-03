# Gidney2025: Arithmetic/Adders

[Back to semantic index](../../README.md)

File placement identifies the subject; it does not assert that every obligation is closed.

September 29: `gidneyAddNoCarry` and the leaves it calls carry placed rows
(`∀ base < dim .` first; `QParamSpec/Hoare/PlacedRow.lean`). The adder's placed coherent
spectator-framed row is `HoareAddNoCarryRow.placed_block`, proved from its callees' placed rows
alone through `HoareAddNoCarryChain.chainP`; `PlacedWords` holds the placed word maps;
`cells_of_row` reads the basis cells at placement `0`. The placed cell
contracts (`cells_contract_at`, `HoareAddNoCarryPlacement.source_contract`) still read
the shifted lowered body.

- [AddConstIsAddition](AddConstIsAddition.lean)
- [CarryClean](CarryClean.lean)
- [ConstAdderMaps](ConstAdderMaps.lean)
- [ConstAdders](ConstAdders.lean)
- [CxCascade](CxCascade.lean)
- [HoareAddNoCarry](HoareAddNoCarry.lean)
- [HoareAddNoCarryAvoids](HoareAddNoCarryAvoids.lean)
- [HoareAddNoCarryChain](HoareAddNoCarryChain.lean)
- [HoareAddNoCarryCoherent](HoareAddNoCarryCoherent.lean)
- [HoareAddNoCarryLabels](HoareAddNoCarryLabels.lean)
- [HoareAddNoCarryPlacement](HoareAddNoCarryPlacement.lean)
- [HoareAddNoCarryRow](HoareAddNoCarryRow.lean)
- [HoareCascadeCells](HoareCascadeCells.lean)
- [HoareCascadeConditionalConsume](HoareCascadeConditionalConsume.lean)
- [HoareCascadeConsume](HoareCascadeConsume.lean)
- [HoareCascadeContract](HoareCascadeContract.lean)
- [HoareCascadeFamily](HoareCascadeFamily.lean)
- [HoareConstAddCaller](HoareConstAddCaller.lean)
- [HoareConstAddChain](HoareConstAddChain.lean)
- [HoareConstAddCoherent](HoareConstAddCoherent.lean)
- [HoareConstAddConsume](HoareConstAddConsume.lean)
- [HoareConstAddPairs](HoareConstAddPairs.lean)
- [HoareConstAddSource](HoareConstAddSource.lean)
- [MeasAdderShared](MeasAdderShared.lean)
- [PlacedWords](PlacedWords.lean)
