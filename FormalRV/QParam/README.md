# QParam: readable parametric circuits

The `.prog` language represents gates, bounded loops, gadget calls, placements and measurement. Scalar parameters keep an algorithm compact until a parameter instance is selected.

## A small example

`for 0 ≤ i < n: H(base+i)` addresses n distinct wires; replacing `base+i` by `base` acts repeatedly on one wire. Equal gate counts therefore need not mean equal depth or equal semantics.

Specifications and the text reader are in [QParamSpec](../QParamSpec/README.md); [Descent](../Descent/README.md) owns compilation to PPM.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [GateLang.lean](GateLang.lean), the index of its parts in [GateLang/](GateLang/)
- [GateLangLemmas.lean](GateLangLemmas.lean)
- [Elab.lean](Elab.lean)
- [Unitary.lean](Unitary.lean)
- [EmbedIsAMap.lean](EmbedIsAMap.lean)
- [ExprBounds.lean](ExprBounds.lean)
- [DepthOne.lean](DepthOne.lean)
- [ExE_Loops.lean](ExE_Loops.lean)
- [Ex1_HBandWires.lean](Ex1_HBandWires.lean)
- [Ex1_ParallelH.lean](Ex1_ParallelH.lean)

<details>
<summary>Additional modules in this directory</summary>

[ExA_Reversible](ExA_Reversible.lean), [ExB_HPhase](ExB_HPhase.lean), [ExG_NestedShape](ExG_NestedShape.lean), [ExH_QFT](ExH_QFT.lean), [ExJK_ModExp](ExJK_ModExp.lean).

</details>
