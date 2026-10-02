# Persistent add-back: conditional source-row preparation

The user authorized conditional ensures, preserving the circuit. The compact clause below
is now installed in the canonical `gidneyModAddBackRec` source. Its ten parser checks passed;
the source proof and caller migration are under validation. No circuit, record extent,
`.qppm` file or outcome bound changed. The source-aware build is running; fresh aggregate
bindings, implementation census and hashes remain required before a checkpoint claim.

## Checked instrument facts

`HoareModAddBackRecord` proves classical reconstruction on the persistent record for every
input matrix, using the actual command's final measurement and its parsed-call lowering.
`HoareModAddBackCoherentTail` consumes the supplied conditional-adder source row through
its marginal, then selects the final flag release. The discarded scratch band is disjoint
from the flag and persistent record. No exact scratch-record distribution is needed.

`HoareModAddBackLabels` supplies the actual sign-copy labels, their conditional-adder index
and persistent-record freshness. `HoareModAddBackChannel.command_selected` composes the
sign copy with that row consumer. `HoareModAddBackPoststate` identifies the selected sign
as `(-1)^(m*wrap(bits,b))`, the cleared flag, the retained record `m`, and the result word.

The channel/poststate check uses immutable imports from the validated fourth-step caller
checkpoint. It is explicitly historical-framework evidence while the conditional framework
rebuilds. Normal builds against the new framework remain required. These helpers establish
no source-row implementation, census edge or new aggregate checkpoint.

## Original proposed clause (superseded by the compact candidate below)

The quantum declaration is `q: 3*(bits+2)`. Consequently, the `given` band's endpoints
subtract that declaration width to denote the command's absolute wire `cb+rOff`.
`RecordRelativePlacement` proves this arithmetic bridge. A row proof must evaluate this
declaration in the actual context; it must not substitute a zero-base context silently.

```text
spec gidneyModAddBackRec:
  ∀ base < dim . ∀ m < 2 . ∀α .
    requires 1 ≤ bits ∧ base + 3*(bits+2) ≤ cb
      ∧ bits ≤ rOff ∧ cb+rOff+1 ≤ dim
    assumes {{ Σ z < 2^dim . (Σ b < 2^(bits+1) . α(z + 2^dim*b) * (
      |z⟩_q[0, base)
      ⊗ |0⟩_q[base, base+3*(bits+1) : 3)
      ⊗ |b⟩_q[base+1, base+3*(bits+1)+1 : 3)
      ⊗ |0⟩_q[base+2, base+3*(bits+1)+2 : 3)
      ⊗ |z >> (base+3*(bits+1))⟩_q[base+3*(bits+1), base+3*(bits+1)+2)
      ⊗ |0⟩_q[base+3*(bits+1)+2]
      ⊗ |z >> (base+3*(bits+1)+3)⟩_q[base+3*(bits+1)+3, cb)
      ⊗ |0⟩_q[cb, cb+bits)
      ⊗ |z >> (cb+bits)⟩_q[cb+bits, cb+rOff)
      ⊗ |0⟩_q[cb+rOff]
      ⊗ |z >> (cb+rOff+1)⟩_q[cb+rOff+1, dim) )) }}
    ensures {{ sqrt(1/2) * (Σ z < 2^dim . (Σ b < 2^(bits+1) .
      α(z + 2^dim*b) * (-1)^(m*bit(b,bits)) * (
      |z⟩_q[0, base)
      ⊗ |0⟩_q[base, base+3*(bits+1) : 3)
      ⊗ |(b+bit(b,bits)*p)%2^(bits+1)⟩_q[base+1, base+3*(bits+1)+1 : 3)
      ⊗ |0⟩_q[base+2, base+3*(bits+1)+2 : 3)
      ⊗ |z >> (base+3*(bits+1))⟩_q[base+3*(bits+1), base+3*(bits+1)+2)
      ⊗ |0⟩_q[base+3*(bits+1)+2]
      ⊗ |z >> (base+3*(bits+1)+3)⟩_q[base+3*(bits+1)+3, cb)
      ⊗ |z >> (cb+bits)⟩_q[cb+bits, cb+rOff)
      ⊗ |m⟩_q[cb+rOff]
      ⊗ |z >> (cb+rOff+1)⟩_q[cb+rOff+1, dim) ))) }}
    given c[cb+rOff-3*(bits+2), cb+rOff+1-3*(bits+2)) = m
    outcomes none
```

The half weight is inside the ket as its square root. This is a subnormalized branch,
including for zero or unnormalized amplitudes. The existing `outcomes none` is preserved.
This unit therefore does not face `mxDescending`'s separate fixed-word outcome issue.
The spectator slices omit only the conditional adder's scratch records in the output.

## Remaining obligations before installation

1. Parse the candidate and prove exact source fields, including the condition and declaration
   width. Check the outer square-root scale and the amplitude/product parse shape.
2. Prove the actual writer family's input facts, finite-sum density, output label/phase and
   named-wire complement. Instantiate the relative record bridge at the declaration width.
3. Use the existing parsed conditional-adder row to discharge the channel's row hypothesis.
   Prove source-owned local/prepared/physical wrappers bound to the actual add-back call.
4. Derive the existing per-basis cell consumers from the conditional row by classical
   reconstruction; preserve their bindings and the third-loop basis chain.
5. Install the `.prog` change with those consumers, run the source-aware refresh, freeze the
   aggregate, and repeat bindings/census/rehash before recording a source-row milestone.

The third-loop lookup-vent repair A2 remains unapplied. Its coherent forward row also needs
this persistent flag row; reverse-step phase agreement and the final program outcomes remain
separate obligations. No paper defect is inferred from the proof elaboration fixes here.

## Persistent add-back conditional bridge checked (2026-09-17)

The seven new family/writer/envelope/footprint/prepared/condition/conditional modules pass
together with their instrument prerequisites against the frozen historical framework:
69 clean checks, 19 dependency gates,
5 use gates, 535 frozen inputs and
512 immutable imports. All expected gates appeared and all hashes match.
Evidence: `tmp/addback-conditional/frozen-validation.json`.

The candidate source copy also passes ten checks using the installed frontend bodies:
input and output ASTs, square-root scale, condition, declaration width, binders, requirements,
outcomes, resource clause, all other spec rows and unchanged actual circuit declarations.
Evidence: `tmp/addback-conditional-candidate/validation.json`. This is a candidate `.txt`
copy; the canonical `.prog` remains unchanged.

`HoareModAddBackConditional.from_child` proves the local conditional triple and spends its
child-row hypothesis. `conditional` supplies the existing parsed conditional-adder row.
The input names every physical wire; the output forgets exactly the scratch band and retains
the persistent record. The assertion's record base is explicitly the actual parsed quantum
declaration width. The branch has density weight one half and its stated sign, without any
normalization premise or loss of spectator correlations.

This is NOT a canonical conditional source implementation or a new census edge. Normal
builds against the current framework are pending in the existing sequential helper queue,
now extended to sixteen target modules. The active aggregate's 1328 source
hashes match both root and snapshot; that rehash does not infer build completion.
The aggregate build, fresh bindings/census and its final recorder remain separately tracked.

The old basis consumers still require conversion by selected-branch support and classical
reconstruction, with the existing pair/polarization machinery for arbitrary input matrices.
See `GidneyAddBackBasisMigration_2026_09_17.md`. Canonical source installation, source-owned
row wrappers and consumer migration must be validated together. A2 is unapplied. Reverse
phase agreement, readout outcome normalization, recursive coverage and final outcomes remain
open. No new paper defect is inferred from mechanical proof elaboration fixes.
No `.prog`, `.qppm`, circuit or success bound changed in this continuation.

## Current compact candidate (uninstalled)

The spectator is written first and then the specified data bands override it.
The maintained writer meaning and exact parser shape are checked above.

```text
spec gidneyModAddBackRec:
  ∀ base < dim . ∀ m < 2 . ∀α .
    requires 1 ≤ bits ∧ base + 3*(bits+2) ≤ cb ∧ bits ≤ rOff ∧ cb+rOff+1 ≤ dim
    assumes {{ Σ z < 2^dim . (Σ b < 2^(bits+1) . α(z + 2^dim*b) * (
      |z⟩_q[0, dim)
      ⊗ |0⟩_q[base, base+3*(bits+1) : 3)
      ⊗ |b⟩_q[base+1, base+3*(bits+1)+1 : 3)
      ⊗ |0⟩_q[base+2, base+3*(bits+1)+2 : 3)
      ⊗ |0⟩_q[base+3*(bits+1)+2]
      ⊗ |0⟩_q[cb, cb+bits) ⊗ |0⟩_q[cb+rOff] )) }}
    ensures {{ sqrt(1/2) * (Σ z < 2^dim . (Σ b < 2^(bits+1) .
      α(z + 2^dim*b) * (-1)^(m*bit(b,bits)) * (
      |z⟩_q[0, cb) ⊗ |z >> (cb+bits)⟩_q[cb+bits, dim)
      ⊗ |0⟩_q[base, base+3*(bits+1) : 3)
      ⊗ |(b+bit(b,bits)*p)%2^(bits+1)⟩_q[base+1, base+3*(bits+1)+1 : 3)
      ⊗ |0⟩_q[base+2, base+3*(bits+1)+2 : 3)
      ⊗ |0⟩_q[base+3*(bits+1)+2] ⊗ |m⟩_q[cb+rOff] ))) }}
    given c[cb+rOff-3*(bits+2), cb+rOff+1-3*(bits+2)) = m
    outcomes none
```

## Conditional add-back basis bridge checked (2026-09-17)

The four new delta/basis-label/basis/placed modules pass with all instrument prerequisites
against the frozen historical framework: 85 clean checks,
24 dependency gates and 7 use gates;
539 frozen source inputs and 512 immutable imports.
All gates appeared and all hashes match. Evidence: `tmp/addback-basis/frozen-validation.json`;
checked source archive: `tmp/addback-basis-validated-checkpoint`.

`HoareModAddBackBasis.cells_of_rows` consumes the conditional row for both readings at each
basis amplitude. It transports support from the scratch marginal, reconstructs the full
classical-record output, and invokes the existing Kraus support theorem for arbitrary
matrices, including off-diagonal and spectator correlations. `BasisPlaced.placed_of_rows`
matches the existing cell lists and consumes that row hypothesis. `BasisPlaced.placed`
supplies the actual conditional-adder source row through the checked conditional bridge.
The dependency gates exclude the old add-back sequence and source-block proofs.

The source condition, half weight and phase are retained without a normalization premise.
This is preparation for migration, not a canonical conditional source implementation or
a new census edge. No existing caller has been repointed. Normal checks are queued in the
existing single sequential pipeline, now with 20 helper targets; no second build was started.
The active aggregate's 1328 source hashes still match in root and snapshot.
That rehash does not infer aggregate build completion or a fresh implementation census.

The remaining canonical migration must split the row/data and proof imports to avoid a
cycle, replace the old basis writer/binder equalities in the third-loop handoff and arithmetic
wrappers, and bind the conditional row to the actual parsed command. Then refresh the source
modules, build the frozen aggregate, validate bindings, run the implementation census and
rehash both workspaces. See `GidneyAddBackBasisMigration_2026_09_17.md` for exact interfaces.
A2 remains unapplied; actual conditional third-loop rows, phase agreement, readout outcome
normalization, complete recursive coverage and final outcomes remain open. No `.prog`,
`.qppm`, circuit or success bound changed here. No additional aggregate checkpoint is claimed.


**Validated conditional add-back continuation of checkpoint eleven (2026-09-17):**
The actual parsed `gidneyModAddBackRec` row now has spectator amplitudes and a conditional
output carrying the exact half weight and wrap-dependent phase. SourceRowAt, SourceSemanticAt,
placement binding and both-readings cell consumers passed; existing third-loop cell callers
consume the canonical row. A fiber-amplitude adapter also retains the phase for coherent callers.
The circuit, resource clauses and success bounds are unchanged; A2 remains unapplied.
The source-aware aggregate passed 4786 jobs over 1376 frozen inputs,
including 20 external `.prog`/`.spec` files and their includes.
All 656 clean, 45 dependency and 21 use gates were present.
Fresh parsed bindings, implementation census and live/snapshot hashes passed. Gidney has
49 source rows, 48 with implementation theorems,
6 with semantic-row theorems, 35 call-bound and
22/48 consumed. These counts do not establish full
semantic adequacy. Conditional third-loop rows, A2, readout outcome normalization, complete
recursive use and final outcomes remain open. `.qppm` is untouched.
Evidence: `tmp/addback-migration/aggregate-validation.json`, fresh census and
`tmp/addback-canonical-validated-checkpoint`.
