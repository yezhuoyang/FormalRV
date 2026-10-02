# The cascade row at spectator scope (2026-09-16)

Scope: `spec cxCascade` in `FormalRV/Audit/Gidney2025/Gidney2025.prog` and, identically, in
`FormalRV/Audit/CainXu2026/CainXu2026.prog` (CainXu's row is DERIVED from Gidney's by field
equality, `CainXu2026.HoareCascadeContract.block_iff`, so the two texts must stay the same).  This
is the first callee row of the third and fourth loops re-shaped for option A: every callee row of
a coherent parent goes coherent with spectator scope, and the parent consumes the row.

## Why the two-band row could not be consumed

The old row named its two bands only: `Σ z < 2^(2*n) . α(z) * (|z % 2^n⟩_c ⊗ |z >> n⟩_t)`.  Its
`assumes` is read by `satisfiesKetStab`, which forgets the UNNAMED wires and compares band
marginals.  A coherent parent runs the cascade on a superposition ENTANGLED with the other wires,
whose band marginal is MIXED — no amplitude function `α` makes the old `assumes` true of it, so the
old row says nothing on such an input.  (The per-basis consumers were never affected: a basis
input has DEFINITE cells, so its band marginal is the pure `|x, y⟩` whatever the spectators do.)

## The full-register form

The family now names every wire without slice arithmetic:

```
Σ z < 2^dim . (Σ x < 2^(2*n) . α(z + 2^dim*x)
  * ( |z⟩_q[0, dim)
      ⊗ |x % 2^n⟩_q[cBase, cBase + cStride*n : cStride)
      ⊗ |x >> n⟩_q[tBase, tBase + tStride*n : tStride) ))
```

`writeBits` folds `setAt` LEFT TO RIGHT, so a later factor overwrites the wires it names: the
register word `z` is written first and the two strided bands overwrite their cells.  This handles
bands of ANY stride and position (the loops call the cascade with stride 1 and stride 3 rails
interleaved with other rails), where the contiguous `|z >> lo⟩_q[lo, hi)` slices of `gLoop1`'s row
would not fit.  The label map is not injective in `z` (the bits under the bands are dead), and
nothing needs it: the family's vector is the plain sum over `(z, x)` (`family_vector`), the
density is `superOf` over the pair index (`family_density`), and consumers reindex by summing
over fibers (`sum_collectAmplitude`).  The `requires`, the body, the resource column and every
call site are unchanged.

## The proof

`Semantic/CxCascade` keeps `ccEnc`/`ccEnc_step` verbatim (GE2021's shared leaf rows reuse them)
and adds `ccEnc_step_on`: the cascade's action on an assignment carrying `a` on the control band
and `b` on the target band, whatever the other wires hold.  `HoareCascadeContract.block` is the
row on the superposition: `names_all` (the assumes names every wire, so `satisfiesKetStab` is the
full density equality), `family_density` on both sides, `superOf_map` with
`IsPairChannel.gateCom` (the gate acts on every member), `ccEnc_step_on` on each member.  The
old `specTriple` `cxCascade_correct` is retired.

## The consumers keep their statements

* `HoareCascadeCells.source_cells` (the per-basis cells triple, 15 uses) now takes the
  amplitude-indexed rows `∀ α, BlockAt … {c with amps := ("α", α) :: …}` instead of one
  Dirac-amplitude `BlockAt`: a basis input is the family member at the Dirac amplitude whose
  spectator word is the input's OWN bits (`bitWord`), so `triple_of_basis_support` reduces the
  triple to those members (`label_of_cells`, `cells_of_label`).  Seven call sites re-pointed
  (one line each); `basisCtx` stays for the shared swap rail, whose rows still have the two-band
  shape.
* `HoareCascadeFamily.source_family` (the band-marginal triple the shared swap contracts chain
  three times) now takes the CONCRETE lowered command: for an abstract command a full-register
  row says nothing about a state mixed on the spectators, but the cascade AVOIDS every other wire
  (`command_avoids`), so the band marginal moves through it (`c_eval_forgetRest_comm`); on the
  marginal — the family vector with spectator word zero, left alone by forgetting
  (`vector_forget`) — the row applies at the collected amplitude (`reindex_vector`).  Four call
  sites in `Audit/HoareSwapContracts` re-pointed.

## What this buys

`gLoop1`'s coherent proof already handled its cascade at the channel level; the loops above it
(`gLoop3Step`, `gLoop3`, `gLoop4Step`, `gUnloop3*`, the tail) can now consume `cxCascade`'s ROW
on their superpositions.  The same recipe applies to the other `∀α` callee rows (`lookupPP`,
`accYSwapG`, `gidneyCompare`, `maskedPhaseFlips`, `ventCorrectAt`).  The third loop itself waits
on the decision in [the third-loop note](GidneyThirdLoopReadouts_2026_09_16.md).
