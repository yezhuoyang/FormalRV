# Gidney2025 · The register swap from three cascades

[Paper audit](../../../README.md) · [semantic guide](../../README.md)

Prove the parsed `accYSwapG` row from the three parsed `cxCascade` rows alone: each cascade row names every wire, so its pair action is read from the row by polarization, and the swap's action is their composition. The register-word facts the proof uses (`swapRegSN`, `swap_word`, `PairAction`) are in [Audit/Semantic/Shared/FullState](../../../../Semantic/Shared/FullState).

**Example.** Three xor cascades, target from control, control from target, target from control, exchange two separated strided registers and leave every other wire alone.

<details>
<summary>Proof modules (5)</summary>

- [HoareSwapCells](HoareSwapCells.lean)
- [HoareSwapChain](HoareSwapChain.lean)
- [HoareSwapContracts](HoareSwapContracts.lean)
- [HoareSwapFullRow](HoareSwapFullRow.lean)
- [HoareSwapSpectatorChain](HoareSwapSpectatorChain.lean)

</details>
