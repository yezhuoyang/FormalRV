# Persistent add-back: preserving the existing basis consumers

The user chose conditional ensures, preserving the paper circuit. The canonical
`gidneyModAddBackRec` row now contains the compact conditional clause, and its existing
basis consumers have been migrated in source. These edits are under Lean validation.
The ten canonical parser checks passed; the full proof/caller build and fresh census remain
pending. The earlier preparation and migration plan below document how this change was derived.

## Current bridge and its limits

The proposed coherent input names every wire. Its output names every wire except the
conditional adder's scratch records. The persistent flag record remains named and has the
selected value `m`. Its ket has scale `sqrt(1/2)` and phase `(-1)^(m*bit(b,bits))`.
These are subnormalized branches for arbitrary amplitudes, including zero amplitudes.

The candidate local triple is assembled in `HoareModAddBackConditional`. Its child-hypothesis
version calls `HoareModAddBackPrepared.prepared_selected`, and its closed version supplies
`HoareConstAddConsume.placed_masked`. The record condition retains the explicit requirement
that the assertion context's record base is the parsed declaration width `3*(bits+2)`.
No zero-base call context is silently identified with that assertion context.

The implementation census must not count this preparation as a conditional source row:
the canonical source has no conditional clause yet. The aggregate build and the normal
helper build are separate validation requirements. Their reports determine their status;
this design note is not evidence that either has completed.

## Basis-consumer migration

The existing consumers require `CellStep` on arbitrary matrices satisfying the input cells.
A theorem restricted to one prepared ket does not establish that requirement. Nor does a
selected branch alone establish the unconditioned output required by those consumers.

The intended conversion is:

1. Instantiate the new source row at the same placement and amplitude family for both
   `m = 0` and `m = 1`. The input assertion is independent of `m`; prove that context fact.
2. Use each selected postcondition to obtain support on the output data rails and cleared
   flag. These cells are outside the forgotten scratch band. Every output family label has
   those fixed cells when the input data word is fixed. The branch scale and phase therefore
   cause no support assumption or normalization requirement.
3. Transport that support from the scratch marginal to the selected output. Use disjointness
   of the desired cells and scratch wires, not a claim that the scratch distribution is known.
4. Reconstruct the actual unconditioned output with the classical-record equation and sum
   the two supported branches. Use the existing linear support lemmas.
5. Extend the prepared coherent reading to the arbitrary-matrix input domain using the
   existing pair/polarization machinery behind `cells_of_block`. A conditional analogue must
   consume the source row, rather than call the old add-back sequence theorem again.
6. Repoint the placed basis consumer and then the third-loop basis chain. Preserve all
   existing parsed-call bindings. The canonical `.prog` edit and consumer migration must be
   validated together by source-aware refresh, frozen aggregate build, fresh bindings/census
   and root/snapshot rehash.

These steps remain obligations until their Lean theorems and canonical source binding exist.
No old basis consumer has been repointed yet.

## Concrete interfaces to migrate together

The preparation now has a separate `HoareModAddBackBasis` proof that consumes a conditional
row hypothesis for every amplitude and both readings, and `HoareModAddBackBasisPlaced` adapts
its result to the existing placed input and output cell lists. Their validation reports,
not this description, determine whether those proofs have passed. They do not yet consume
a canonical source-owned conditional row.

The canonical migration must address these existing interfaces in one source-aware build:

* `HoareModAddBackSource.source_fields`, `block`, `parsed`, and `minimal_admission` still
  state or prove the old basis row. The data writers and `result_value` remain useful
  arithmetic/cell helpers, but must no longer be identified with the new row's assertions.
* `HoareModAddBackPlacement.requires_of_layout` must establish the actual placed `base`
  requirement. `source_contract` must consume the conditional source row and derive the
  cell contract through the two readings. Its old writer-field equalities cannot survive.
* `HoareLoop3AddBackHandoff.parsed_handoff` explicitly identifies the old `assumes` writer
  and the singleton `b` binder. Both claims must change. Its successor-cell calculation,
  actual call, evaluated arguments, layout and persistent-record identity remain needed.
  The existing `backContext` inherits the caller's record base. The conditional row's
  context must instead establish the callee's parsed declaration base `3*(ell+2)`;
  `HoareModAddBackCondition.endpoints` then proves that the relative condition selects
  the original absolute persistent slot. Include the actual placement, reading and
  amplitude instantiations. Do not assume the parent and callee declaration widths agree.
* `HoareLoop3Arithmetic` explicitly identifies the old `ensures` writer and invokes
  `HoareModAddBackPlacement.source_contract`. Preserve its actual lowering and sequential
  cell consequence while replacing those two source-interface dependencies.
* `HoareLoop3Middle`, `HoareLoop3ArithmeticFrame`, and `HoareLoop3LookupArithmetic` mention
  the old output writer as a cell-description helper. Their cell equalities may remain
  valid, but they must not be reported as the conditional row's quantum assertion.

There is an import-cycle constraint: `HoareModAddBackPlacement` currently imports
`HoareModAddBackSource`, while the new conditional proof imports `Placement` through its
channel prerequisites. Simply importing the conditional proof into the old `Source` module
would introduce a cycle. Separate the parsed-row/data declarations and source-independent
placement/lowering facts from the conditional source proof and its consuming cell adapter.
Preserve the reflected row's namespace and all actual parsed-call bindings during that split.
Do not replace a source binding with an equality to a hand-written program or interpreter.

The current normal framework build freezes these old source interfaces. This migration is
not applied during that build. It requires its own refreshed reflected modules, frozen
aggregate, fresh bindings and implementation census, and rehash in both workspaces.

## Classification

The missing ability to state a record-conditioned branch was an assertion-language limit;
the chosen extension preserves the circuit. The compact spectator writer is a candidate
assertion refactoring, not a claimed paper correction. Elaboration fixes in the new helper
proofs are proof engineering issues, not evidence of a paper bug.

The separate A2 lookup-readout vent transcription repair is still unapplied. Its circuit,
lowering, recursive use, record extent and resource accounting must move together with the
third-loop coherent contract. Reverse-step phase agreement, readout outcome normalization
and the final program outcome claims remain independent open obligations.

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


## Validation consolidated for canonical migration (2026-09-17)

The intermediate framework build and its waiting helper controller were intentionally
stopped, with cache preserved, at 4175/4754 jobs and no observed errors. This supersedes
the earlier instruction to wait for those pipelines. No validation success is inferred.
The 1328 frozen input versions, manifest, partial logs and prior ledger are archived in
`tmp/conditional-validation-consolidation`; root and snapshot hashes matched before edits.
No owned cache-mutating build remains active. Canonical row and caller migration now
proceed together before one fresh source-aware build, census and aggregate rehash.
`currentSourceAggregateVerified` remains false. Do not restart the old queue or its recorders.


## Canonical conditional add-back migration in progress (2026-09-17)

The canonical `gidneyModAddBackRec` source row now has placement, reading and amplitude
binders, spectator scope, and the record-conditioned output with its square-root half
scale and wrap-dependent phase. This is the authorized assertion-language migration;
the circuit, resource claims and success bounds are unchanged. A2 remains unapplied.

Parsed-row/data declarations were split from the proof to avoid a Source/Placement cycle.
The new source proof uses SourceRowAt and SourcePreparedAt, binds the actual lowered call,
and consumes the conditional-adder row. The caller adapter consumes both conditional
readings through the checked basis-support bridge. The third-loop handoff/arithmetic
interfaces now refer to the coherent source assertions; their old writer expressions
remain only cell-description helpers. The callee context uses its own declared record base.
Physical-state/SourceSemanticAt proofs are drafted in a separate module.

These edits are UNDER VALIDATION, not a completed checkpoint. The source-aware focused
build is `tmp/addback-migration/source-row-build.log`, frozen at 540 inputs; source reader
refresh was explicitly requested. Fresh caller/aggregate builds, binding inventory,
implementation census and root/snapshot hashes remain required. The earlier intermediate
framework pipeline and waiting helper queue were intentionally superseded and stopped;
their evidence is preserved in `tmp/conditional-validation-consolidation`.
No claim that all three paper proofs are complete is made.


### External source inputs added to the freeze

The aggregate reads 20 external `.prog`/`.spec` files, including the recursive shared include;
previous manifests explicitly hashed only the four paper source files. All 20 currently
match root and snapshot. This is an input-coverage repair in validation, not a paper bug.
`tmp/audit_source_inputs.py` now discovers reflected binding inputs and recursive `use`
references. The final validator freezes and rehashes these files and requests a refresh of
all aggregate source bindings. Evidence: `tmp/addback-migration/external-source-audit.json`.
No auxiliary source file was edited. The current 540-input focused build predates this
validator repair and is not an aggregate milestone.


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
