# Windowed arithmetic

Windowing replaces bit-by-bit controlled additions by table lookup plus addition for each group of bits. The table, adder contract and cleanup must all match.

## A small example

With two-bit windows, a window value w selects a precomputed multiple T[w]. The caller adds that row and then erases the lookup workspace. A smaller lookup count does not by itself prove the resulting exponentiation semantics.

Distinguish value-correct circuits from count-faithful skeletons, and inspect modular/no-wrap and measured-uncompute hypotheses. `WindowedCircuitCorrect` is the value path; `WindowedCostModel` is the counting model.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [WindowedCircuitCorrect.lean](WindowedCircuitCorrect.lean)
- [WindowedCircuit.lean](WindowedCircuit.lean)
- [WindowedLookupSelect.lean](WindowedLookupSelect.lean)
- [WindowedGrayLookup.lean](WindowedGrayLookup.lean)
- [WindowedCopySemantics.lean](WindowedCopySemantics.lean)
- [WindowedArith.lean](WindowedArith.lean)
- [WindowedCostModel.lean](WindowedCostModel.lean)
- [WindowedInPlace.lean](WindowedInPlace.lean)
- [WindowedLookupAdd.lean](WindowedLookupAdd.lean)
- [WindowedModN.lean](WindowedModN.lean)

<details>
<summary>Additional modules in this directory</summary>

[WindowedModNInPlace](WindowedModNInPlace.lean).

</details>
