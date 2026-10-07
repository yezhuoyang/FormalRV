# Gidney2025 · Addition with clean workspace

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Prove constant and register addition, including placement in a larger register, coherent inputs and restoration of carry workspace.

**Example.** On a 3-bit target, adding 3 to 6 gives 1 modulo 8. A coherent contract must also preserve the relative amplitudes of all such inputs.

<details>
<summary>Proof modules (25)</summary>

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

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
