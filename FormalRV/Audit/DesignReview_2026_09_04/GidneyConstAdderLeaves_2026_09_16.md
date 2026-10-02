# The constant adders as coherent leaf rows at their placement (2026-09-16)

Scope: `addConstNoCarry` and `conditionalAddPNC` in `FormalRV/Audit/Gidney2025/Gidney2025.prog`,
the arithmetic primitives the second loop's step calls at `@ shift(dlogBase)`.  Option A (the
user's decision): every callee row of a coherent parent goes coherent with spectator scope, and
each parent consumes its callees' rows.  The chain must be such that a wrong spec anywhere makes
the final outcome unprovable; a difficult spec may stay unproven but is never skipped.

## Why the rows had to change

The previous rows were basis rows in the callee's own coordinates (`∀ x < 2^W .`,
`|0⟩_q[0, 3*W : 3) ⊗ |x⟩_q[1, 3*W+1 : 3) ⊗ …`).  A coherent parent cannot consume them:

* a ket assertion is `satisfiesKetStab`, compared AFTER forgetting the wires it does not name,
  so a row that names only its own bands demands a PURE marginal on those bands — false where the
  parent entangles the operand with its other registers (every `α(z + 2^dim*(…))` family does);
* the row's wires were relative to the call, but the language places circuits only
  (`toBaseCom`'s `embed` arm adds the placement to the accumulator) and never assertions, so a
  parent at `@ shift(off)` had no way to state the callee's row at `off`.

## The rows now

```
spec conditionalAddPNC:
  ∀ base < dim . ∀α .
    requires 2 ≤ W ∧ base + 3*W ≤ cb ∧ cb+(W-1) ≤ dim ∧ 3*W ≤ flag ∧ base + flag < cb
    assumes {{ Σ z < 2^dim . (Σ s < 2 . (Σ x < 2^W . α(z + 2^dim*(s + 2*x)) * (
      |z⟩_q[0, base) ⊗ |0⟩_q[base, base+3*W : 3) ⊗ |x⟩_q[base+1, base+3*W+1 : 3)
      ⊗ |0⟩_q[base+2, base+3*W+2 : 3) ⊗ |z >> (base+3*W)⟩_q[base+3*W, base+flag)
      ⊗ |s⟩_q[base+flag] ⊗ |z >> (base+flag+1)⟩_q[base+flag+1, cb)
      ⊗ |0⟩_q[cb, cb+(W-1)) ⊗ |z >> (cb+(W-1))⟩_q[cb+(W-1), dim) ))) }}
    ensures  {{ … the same with |(x+s*p)%2^W⟩ on the middle rail and no record band … }}
```

`addConstNoCarry` is the same without the flag (`Σ z . Σ x . α(z + 2^dim*x)`, result
`(x+d)%2^W`).  The first binder `base` is the placement of the call; every wire is named — the
ones outside the bands as slices of the spectator word `z`; the ensures forgets the record band
only (the uniform record mixture).  The flag sits below the record band (`base + flag < cb`),
which every call site satisfies (the former `flag < cb ∨ cb+(W-1) ≤ flag` disjunction is gone:
a flag above the records would be a spectator wire that the row could not name).

## How a placement-bound row is stated

`Block b … C` takes ONE command, so a row whose first binder is the placement cannot be a
`Block` of anything (at every other placement the command acts elsewhere and the row is false).
`HoareConstAddCoherent.PlacedRow b de fuel c dim C` is `Block`'s body at `base := off` of the
command `C off` placed at `off`, for every `off < dim`; `placedRow_iff_block` shows it is exactly
`Block` when the command does not depend on the placement.  The row is proved as `placed`
(the clause at one placement, `underBinders … [("α", none)] (c.withVar "base" off) …`),
`placed_row` (every placement), and bound to the literal parsed call at accumulator `off` in
`parsed_const_at`/`parsed_masked_at` — the accumulator is what `toBaseCom`'s `embed` arm passes
for `… @ shift(off)`, so a parent's proof reaches these theorems with its own placement.

## How the rows are proved (from the lowered bodies)

`g_addConstNoCarry_lowerAt`/`g_conditionalAddPNC_lowerAt` give the placed body
`prep ; gidneyAddNoCarry ; prep` at `off`.  The preparation is a basis-permutation gate
(`IsPairChannel.gateCom`, `superOf_map`), the measured adder is the superposition channel
`addNoCarry_superposition` (release cancellation on every label of the family), and the record
mixture commutes with the second preparation (`cEval_mix`, `XCov_of_avoids`).  The family is a
density over `range 2^dim ×ˢ ({0} or range 2) ×ˢ range 2^W` (`family_density`); the parsed
writers on a clean background are the channel's labels (`input_basis`/`output_basis`: a pointwise
`if` normal form of the writers, the wire's region split and discharged by `omega`); the
`assumes` names every wire (`input_names_all`), the `ensures` everything but the record band
(`rest_is_record`); `PreparedAt.block_of_avoids` closes `block_clause` with both side conditions
vacuous.  These units are the BOUNDARY of the coherent chain: their own callee rows
(`prepConst`/`prepMaskedP`, `gidneyAddNoCarry`) are not consumed here — the ledger says so —
and the former child-contract chain (`HoareConstAddChain.sequence`) is listed under `avoids`.

## How the existing per-basis consumers keep the chain

`cells_of_placed` reads a `CellStep` at one basis label off the placed row ALONE: the amplitude
binder is instantiated at the one-label amplitude of the basis input (spectator bits included —
the `assumes` names every wire, so the one-label member IS the basis input), and the output
cells are read off the row's `ensures` (`satCells_of_forgetRest`; the record band is what the
row forgets).  The consumer supplies its own cell lists through wire facts (`labIn_of_facts`,
`labOut_flag`/`labOut_rail0..2`), never a list equality.  `HoareConstAddCaller.source_cells`
(placement `0`; now requires `flag < cb`, which the add-back chain has) and
`HoareConditionalAddSourcePlacement.source_contract`/`source_cells` (placement `off`) are
re-derived this way; `HoareModAddBackChain`, `HoareModAddBackSource`, `HoareModAddBackPlacement`,
`HoareLoop3Arithmetic`, `HoareLoop4AdderReadout` are untouched except for one call-site argument
and two gate lists.  `HoareConstAddSource` is a re-export stub (its former `block` — a one-command
`Block` — cannot exist for a placement-bound row).

## Open

The second loop's step (`gLoop2Step`) and loop (`gLoop2`) and their reverse twins still have
basis rows; under option A they become coherent, spectator-scoped rows consuming these two leaves
(and `gidneyModAddSub`/`gidneyModAddBackRec`, the comparator, the lookups) through `placed` at
their placements.  The `.qppm` twin of the spec is the other agent's.
