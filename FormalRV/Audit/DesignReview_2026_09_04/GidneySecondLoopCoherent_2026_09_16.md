# The second loop as a chain of coherent rows (2026-09-16)

Scope: `gLoop2Step` and `gLoop2` in `FormalRV/Audit/Gidney2025/Gidney2025.prog`, above the two
constant-adder leaf rows ([the leaf note](GidneyConstAdderLeaves_2026_09_16.md)).  Option A: every
callee row of a coherent parent is coherent with spectator scope, and each parent consumes its
callees' ROWS — so that a wrong spec anywhere leaves the rows above it unprovable.

## Consuming a row on a superposition: the fiber amplitude

A coherent parent's state is a superposition over the parent's own index set; a callee's row
speaks about the callee's family `Σ … α(encode …) |lab …⟩` at an amplitude binder.  The two meet
at the FIBER AMPLITUDE (`HoareConstAddConsume`, and its twin for the step in
`HoareLoop2Coherent`):

* each member `i` of the parent's family is carried to a callee index `canon i` whose label is
  the member's label (the label facts — rails, flag, record band — are read off the parent's
  label, `labIn_of_facts`/`labS_of_facts`; the spectator word is the member's own bits,
  `bitWord`);
* the callee's amplitude at an index is the SUM of the parent's amplitudes over the fiber
  (`superOf_reindex`, by `Finset.sum_fiberwise_of_maps_to`), so the callee's parsed `assumes` at
  that amplitude IS the parent's superposition (`prepared_input`);
* the callee's clause (its `BlockAt` at that amplitude, with its `requires` supplied from the
  geometry) then says the parent's state after the call is the callee's parsed `ensures` at the
  same amplitude — after forgetting the callee's record band (`row_on_superposition`,
  `step_on_superposition`), and hence after forgetting ANY list containing it
  (`forgetRest_absorb_subset`).

Nothing about the callee's proof is used: the lemma takes the clause as a hypothesis and the
parent cites the callee's row theorem on the row constant (`placed_const`/`placed_masked`,
`HoareLoop2StepCoherent.block`), which is what the census attributes consumption to.

## Two callees in sequence, and a loop of them

The state after the first callee is known only up to forgetting its record band; the second
callee's `assumes` names that band as a spectator slice.  The proof therefore forgets the first
band BEFORE applying the second callee: `forgetRest B₁ (c_eval C₂ ρ) = c_eval C₂ (forgetRest B₁ ρ)`
because the second body avoids the first band (`c_eval_forgetRest_comm`, `commandAt_avoids`),
and a superset list absorbs the band (`forgetRest_absorb_subset`).  `HoareLoop2StepCoherent`
does this for the two leaves; `HoareLoop2Coherent.trips` inducts over `comAsc (l2Cell …) k` with
the invariant "after `k` trips, forgetting the bands of trips `< k`, the state is the family at
the `k`-fold `loop2Step` value" — the same absorb / commute / consume / commute / absorb step at
every trip, the trip's body avoiding the earlier bands.

## The specs

`spec gLoop2Step` is `∀α .` over `Σ z < 2^dim . Σ x < 2^(n+2) . α(z + 2^dim*x)` with the three
rails at `dlogBase` over `n+2` cells, the record band `[cb, cb+2n-1)` and `|z >> …⟩` slices; its
`requires` is unchanged.  The final label is the parsed `loop2Step` value: the two leaves compose
to the define (`Loop2Arith.loop2Step_is_composite`) and every bit is read off it
(`loop2StepNat_testBit`: the low `n` bits from the fix, bit `n` from the subtraction, the rest
from the operand — so `loop2Step` of an operand reduced modulo `2^(n+2)` has the same `n+2` low
bits, which is what the step's canonical index needs).

`spec gLoop2` is `∀α .` over `Σ z < 2^dim . Σ x0 < modulus * 2^(D-cl) . α(z + 2^dim*x0)` at the
gadget's OWN declared register, `D+2` cells (`q: dlogBase + 3*(D+2)`).  The row used to name `D`
cells; the first trip runs the step at `n = D-1`, whose row names `n+2 = D+1` cells, and a
coherent parent must present its callee's `assumes` exactly — so the two top cells are named too
(they hold `0`: `x0 < 2^D`, and no trip writes them).  Its `requires` is unchanged; the `ensures`
is the parsed `pyLoop2` (`Loop2LoopValue.gPyLoop2_value`), which is the `D-cl`-fold `loop2Step`.

## What was retired

The basis-lane proofs `Loop2StepRow.gLoop2Step_correct`, `Loop2RowCorrect.gLoop2_correct` (and
its call-bound restatements) and `HoareLoop2.parsed_prepared_contract` proved the old rows from
the callees' CHANNELS; they are gone with the specs.  The data-map and strided-cell lemmas the
loop and reverse-loop modules reuse stay.

## The reverse twins

`gUnloop2Step`/`gUnloop2` are the mirror (`HoareUnloop2StepCoherent`, `HoareUnloop2Coherent`):
the masked leaf first at `cb`, then the constant adder at `cb+(n-1)`; the trips at `n = cl+u`
with bands `u*(2cl+u-2)`; the step's canonical index reduces the trip's value modulo `2^(n+2)`
(`unloop2StepNat_testBit_mod`, every bit read off `unloop2Step_is_composite`); the final label
is `x0` by `Loop2Inverse.pyUnloop2_inverts_pyLoop2`.  Two spec points: the reverse step's old
`assumes` named the data rail only and left the operand and helper rails to the unnamed-wire
zero padding of a basis row — a spectator-scoped row names them clean; and the reverse loop's
row names the declared `D+2`-cell register (its old `|0⟩_q[dlogBase + 3*(D-1)]` factor is one
cell of the named rail `0`).

## Open

The third and fourth loops' remaining callees (the modular adders, the comparator, the lookups)
as coherent rows at their placement, then `gOnePrime`, which consumes the loop rows.
