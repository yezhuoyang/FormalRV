# The lookup row at spectator scope (2026-09-16)

Scope: `spec lookupPP` in `FormalRV/Audit/Gidney2025/Gidney2025.prog` — the table lookup the
third and fourth loops (and their reverses) call twice per step.  Second callee row re-shaped
for option A, after [the cascade](GidneyCascadeSpectator_2026_09_16.md); the first MEASURING one.

## The shape

```
Σ z < 2^dim . Σ addr < 2^a . Σ y < 2^W . α(z + 2^dim*(addr + 2^a*y)) * (
    |z⟩_q[0, cb) ⊗ |z >> (cb + (2^a - a - 1))⟩_q[cb + (2^a - a - 1), dim)
    ⊗ |addr⟩_q[addrBase, addrBase+a) ⊗ |y⟩_q[posBase, … : posStride)
    ⊗ |0⟩_q[ppBase, ppBase+2^a) ⊗ |0⟩_q[cb, cb + (2^a - a - 1)) )
```

The register word `z` is written on the two slices AROUND the record band, first; the three
bands (all below `cb`) overwrite it.  The `ensures` repeats the shape without the record factor:
the release measures those wires, so they are what the row forgets, and — unlike the cascade —
a full-register `|z⟩_q[0, dim)` factor would have claimed them.  Spectator wire `q` holds
`z.testBit q` on both slices (`spect_at`), the record band is clean on entry (`labelIn_rec`) and
written by nothing but the release.

## The proof

`HoareLookupWriters`: the members `labelIn v z addr y` (entry) and `label v z addr out` (exit)
are the parsed writers at a family index (`writers_value`, `members_value`); the maintained
per-basis action `lookupPPAct` takes the entry member to the exit member at the looked-up word
(`label_action`, from `lookupPPAct_bands` on the three bands and `lookup_action_off` elsewhere —
the base assignment is carried through untouched, which is what the spectator word needs).  The
family is a `superOf` over `(z, addr, y)` (`family_density`, `encode_injective`).

`HoareLookupContract.source_channel` is `lookup_superposition` on that family (its hypotheses
are the entry member's address, product and record cells); `prepared` forgets the record band
through `forgetRest_normalized_mix` (the band is exactly the exit's unnamed wires,
`post_rest_mem`); `block` is `PreparedAt.block_of_avoids` with BOTH side conditions
discharged by the names: the exit names a subset of the entry (`family_mem`), and nothing is
unnamed on entry (`input_names_all`), so no avoidance is owed — the row holds although the
command measures.

## The consumers keep their statements

* `HoareLookupCells.source_cells` (11 uses) takes the amplitude-indexed rows.  A basis input
  with the fresh cells is the entry member at its own spectator word (`labelIn_of_state`); the
  row's `ensures` at that Dirac amplitude gives the exit member up to the forgotten record band,
  and `satCells_of_forgetRest`/`satCells_forgetRest` carry the output cells (which lie below
  `cb`) through the forgetting.  Six call sites re-pointed (one line each).
* `HoareLookupInput.source_family` (the coherent statement `HoareLoop4LookupCompare` chains
  with the comparator) now applies the row DIRECTLY: a finite family whose members carry the
  source's state on the owned wires is the parsed family at the collected amplitude
  (`sum_collectAmplitude`, `labelIn_of_state`), the exit family is the restored output
  (`label_restore`), and the released band is absorbed into the row's forgotten band
  (`forgetRest_absorb_subset`).  The polarization lemmas of `HoareLookupCoherentUse`
  (`amplitudeVec`, `pair_of_source_rows`, `source_pair`, `retained_pair`, `framed_pair`) and
  `HoareLookupInput`'s `representation` lemmas are retired; `output`, `ampCtx`, `released`,
  `state_spectator` and the `restore` lemmas stay for the fourth-loop compare module.

## The recipe for a measuring callee row

Name every wire on entry; on exit name every wire but the measured band, with slices that skip
it (a full-register factor cannot be used there); prove the channel on the family with the
existing superposition lemma; forget the band with `forgetRest_normalized_mix`; both side
conditions of `block_of_avoids` are then about NAMES only.  `gidneyAddNoCarry`,
`gidneyModAddSub` and `gidneyCompare` follow this recipe next.
