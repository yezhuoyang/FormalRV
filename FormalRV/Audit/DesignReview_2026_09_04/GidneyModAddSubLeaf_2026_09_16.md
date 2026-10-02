# The modular-adder wrapper as a coherent leaf row at its placement (2026-09-16)

Scope: `spec gidneyModAddSub` in `FormalRV/Audit/Gidney2025/Gidney2025.prog` — the one-call
wrapper (`gidneyAddNoCarry(bits+1, cb) @ id()`) the third and fourth loops and their reverses place
with `@ shift(helpBase)` / `@ shift(accBase)`.  Third callee row re-shaped for option A, and the
first leaf after the two constant adders ([the leaf note](GidneyConstAdderLeaves_2026_09_16.md)).

## The shape

The constant adders' shape with the operand rail carried:

```
∀ base < dim . ∀α .
  Σ z < 2^dim . Σ a < 2^(bits+1) . Σ b < 2^(bits+1) . α(z + 2^dim*(a + 2^(bits+1)*b)) * (
    |z⟩_q[0, base)
    ⊗ |a⟩_q[base, base+3*(bits+1) : 3) ⊗ |b⟩_q[base+1, … : 3) ⊗ |0⟩_q[base+2, … : 3)
    ⊗ |z >> (base+3*(bits+1))⟩_q[base+3*(bits+1), cb)
    ⊗ |0⟩_q[cb, cb+bits) ⊗ |z >> (cb+bits)⟩_q[cb+bits, dim) )
```

The `ensures` puts `(a+b) % 2^(bits+1)` on rail 1 and drops the record factor (the release
measures it).  The `requires` is the old one at the placement (`base + 3*(bits+1) ≤ cb`).

## The proof (`HoareModAddSubCoherent`)

`labIn`/`labOut` are the members; `channel_label` is the measured adder's action on a member
(`final_read`, `final_target_sum`, `final_carry`, `final_rest` on the three rails, the base
carried); `channel` is `addNoCarry_superposition` on the family (`bits = J + 1`); the rest is the
constant adders' recipe verbatim minus the preparation gates: `family_density`, the basis normal
forms (`input_basis`/`output_basis` by the eight-region split), `input_names_all`,
`records_rest`, `prepared` (`forgetRest_normalized_mix`), `block_clause`
(`PreparedAt.block_of_avoids`, both side conditions facts about names), `placed`/`placed_row`
(every placement), `parsed_at` (bound to the parsed call at accumulator `off` through
`HoareModAddSubPlacement.call_lower`), `cells_of_placed` (per-basis cells off the row).

## What moved, what did not

`HoareModAddSub` keeps `width`, `band`, `dataWriter`, `input`/`output` (the OLD writers, now plain
definitions), `width_value`, `band_wires`, `data_cells`, `input_cells`, `output_cells` (the
readout chain reads cells through them) and `lower`; its basis-lane pins, `block`, `parsed` and
`child_coverage` are retired.  `HoareModAddSubPlacement.source_contract` was never about this
unit's row — it is the ADDER's placed contract read through the wrapper's cells — and only loses
its two pin conjuncts; the readout chain's single projection follows.  `gidneyAddNoCarry` stays a
per-basis row: the boundary of the coherent chain, as for the constant adders.

## Next

`gidneyCompare` (a measuring comparator with a phase in its `ensures`, called `@ shift`), then
`maskedPhaseFlips`; then `gLoop4Step` as a coherent row consuming `cxCascade`, `lookupPP`,
`gidneyModAddSub`, `conditionalAddPNC`, `gidneyCompare` and `maskedPhaseFlips`, the readouts and
power products at the channel level as in `gLoop1`.
