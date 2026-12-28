# Gidney2025 · Whole program: tail after the primes

[Paper audit](../../../README.md) · [semantic guide](../../README.md) · [Whole-program correctness](../README.md)

The `tailAfterPrimes` row: the exponent-window copy (`HoareTailWindow`), the row's lowering, requirements and window cells (`HoareTailRow`), its stages read through the callees' rows (`TailFramedStages`, `TailFramedActs`), its run and the framed row (`TailFramedRun`, `TailFramedRow`), and the row on a pair of members and as a stage of the branch invariant (`TailPair`, `TailStage`).

<details>
<summary>Proof modules (9)</summary>

- [HoareTailRow](HoareTailRow.lean)
- [HoareTailRow/Lowering](HoareTailRow/Lowering.lean)
- [HoareTailWindow](HoareTailWindow.lean)
- [TailFramedActs](TailFramedActs.lean)
- [TailFramedRow](TailFramedRow.lean)
- [TailFramedRun](TailFramedRun.lean)
- [TailFramedStages](TailFramedStages.lean)
- [TailPair](TailPair.lean)
- [TailStage](TailStage.lean)

</details>
