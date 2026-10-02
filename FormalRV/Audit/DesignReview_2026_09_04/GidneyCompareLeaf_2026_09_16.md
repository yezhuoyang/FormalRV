# The measured comparator as a coherent leaf row at its placement (2026-09-16)

Scope: `spec gidneyCompare` in `FormalRV/Audit/Gidney2025/Gidney2025.prog` — the measured
comparator (`gidneyForward`, the flag mark, the release loop) the fourth loop places with
`@ shift(accBase)` and the reverse third loop with `@ shift(helpBase)`.  Fourth callee row
re-shaped for option A, after the two constant adders and the modular-adder wrapper
([the wrapper note](GidneyModAddSubLeaf_2026_09_16.md)).

## The shape

```
∀ base < dim . ∀α .
  Σ z < 2^dim . Σ x < 2^(2*n) . α(z + 2^dim*x) * (
    |z⟩_q[0, cb)
    ⊗ |x%2^n⟩_q[base, base+3*n : 3) ⊗ |x >> n⟩_q[base+1, base+3*n+1 : 3)
    ⊗ |0⟩_q[base+2, base+3*n+2 : 3) ⊗ |0⟩_q[base+3*n+2]
    ⊗ |0⟩_q[cb, cb+n) ⊗ |z >> (cb+n)⟩_q[cb+n, dim) )
```

Two differences from the adders' shape.  The register word is written on ONE slice `[0, cb)`
first and the rails and the flag overwrite the wires they name (the writer fold runs left to
right), which also covers the two wires between the last carry cell and the flag that the old
relative row left unnamed.  And the `ensures` carries the comparison sign
`(-1)^cmpCarry(n, x%2^n, x>>n)` on the coefficient with the same writer minus the record factor:
the label map is the same on both sides, the phase is a function of the family index.  The
`requires` is the old one at the placement (`base + 3*n+3 ≤ cb`).

## The proof (`HoareCompareCoherent`)

`lab` is the one member label; `channel` is `compare_family` on the family with the packed
operands `x%2^n`, `x>>n`; `family_vector`/`family_density` carry the sign in the coefficient
(`phase_value`: the parsed `(-1)^cmpCarry(...)` at one more unit of fuel is `comparisonPhase`);
the rest is the wrapper's recipe: `input_basis`/`output_basis` by a ten-region split (the two
gap wires and the flag are regions of their own), `input_names_all`, `records_rest`, `prepared`
(`forgetRest_normalized_mix`), `block_clause` (`PreparedAt.block_of_avoids`, both side
conditions facts about names), `placed`/`placed_row`, `parsed_at` (bound to the parsed call
through `HoareCompareSource.call_lower`).  `cells_of_placed` reads the row at the Dirac
amplitude of one basis input; the sign is a unit and the projector `ψψᴴ` does not see it
(`phase_unit`), so the per-basis cells are phase-free as before.

## What moved, what did not

Per-basis consumers: the fourth loop's and the reverse third loop's `cmp_cells` keep their
statements and read cells off `cells_of_placed` (the context now carries `base`).  Coherent
consumers: `HoareCompareInput.source_family` keeps its statement and applies the row at the
collected amplitude (`sum_collectAmplitude` over `(bitWord f dim, a + 2^n*b)`, the sign moved
into the summand); `HoareLoop4Compare.parsed_contract` now states the row under its binders at
`base := accBase`; `HoareLoop4LookupCompare.parsed_sequence` is unchanged.  Retired: the
relative-coordinate row (`HoareCompareWriters.family`, `HoareCompareContract.block_at`/`block`/
`parsed_contract`), the syntactic placement (`HoareComparePlacement.row`, now a stub out of the
closure), the polarization route (`HoareCompareCoherentUse.framed_*`, `HoareLoop4CompareCoherent`,
a stub out of the closure).  Kept: `HoareCompareWriters.owned`/`Values`,
`HoareCompareContract.command_avoids`, `HoareCompareCoherentUse.released`, the sweep, the source
lowering and the inverse.  The comparator's body is the boundary of the coherent chain (no
callee row consumed: its children are the propagate cells and the release loop).

## Next

`maskedPhaseFlips`; then `gLoop4Step` as a coherent row consuming `cxCascade`, `lookupPP`,
`gidneyModAddSub`, `conditionalAddPNC`, `gidneyCompare` and `maskedPhaseFlips`, the readouts and
power products at the channel level as in `gLoop1`.
