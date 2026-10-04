# Global dimensions and local gadget arguments — 2026-09-19

## Resource defect and repair

The two original Lookup inputs were required positives but failed the global-capacity gate.
A gadget scalar could shadow a program-wide register dimension while R2 generated maintenance.
The small Steane reproduction needs 61 measurements and 21 physical data qubits; interpreting
its global `n = 3` under a local argument `n = 0` loses required maintenance.

`Qppm_hygiene.normalize` now separates mutable gadget formals from ambient names before
effect analysis, recursive summaries and allocation. It finds nonidentity positional bindings
across all bodies. Shadowing loop binders count too: `touch(n)` inside a loop binding `n` is
not a global identity call. Fresh names avoid all existing names, including sum binders.
Body substitution respects lexical shadowing, while bounds use their enclosing scope.
Identity-only interfaces retain their spelling. Public parameters, dimensions, code selection
and witness stay unchanged. Refusal diagnostics translate fresh formal names back to the source.

The preexisting implicit-callee-capture check still runs first. The QEC global-capacity gate
still checks the actual emitted file, and independently authored captured QEC is still refused.
No noise or fault-tolerance assumption was added.

## Lean boundary

`SourceFormalRenaming` proves simultaneous fresh renaming preserves numeric source fields for
arbitrary values and array environments, and leaves global capacity expressions unchanged.
Its executable checker compares entire gadget bodies with QPPM's capture-avoiding substitution
and preserves the entire public header and ordered gadget interface. Accepted checks provide
the freshness/uniqueness premises of the numeric theorem for every represented body index.
All eight generic clean-proof gates pass.

`GlobalCapacity/OriginalLookupScope.lean` and `OriginalLookupExampleScope.lean` contain actual
OCaml-normalized data. Lean independently parses each original source, checks file freshness,
checks the complete formal-renaming relation and proves header preservation. Both normal builds
pass. The review script regenerates and compares these artifacts, and the root imports them.

`NativeScopedArtifact` now composes the checked scope relation with the original source parser,
actual target text, native-plan gates, code selection, extraction, recursion and capacity checks.
The exporter chooses this explicit additional-pass certificate when normalization changes the
source. Its exact-source path and public certificate API are retained. The resource driver uses
the same normalized source as the native checks and supports both paths. Compact declarations
reuse `artifact_data` to omit editor metadata without bypassing kernel checking.

`GlobalCapacity/Repaired.lean` checks the actual original `Captured.qppm` through that full
artifact endpoint. `ScopedResources.lean` adds all four allocation spaces at n=3 and proves a
46-qubit QEC reservation: 21 data qubits plus 25 ordinary ancillas. It includes rejection controls
for changed global width, a missing gadget and a dropped body. All seven gates pass. Both exact
and normalized resource-driver paths pass end to end. The driver builds the compact-data
dependencies explicitly and omits runtime preview of noncomputable data; kernel checks remain.

`GlobalCapacity/OriginalLookupTarget.lean` now checks the unchanged original `Lookup.qppm`
against its registered `Lookup.qec`. Its split data, native-plan and text modules connect the
independently parsed source, checked normalization, all native-plan checks, code selection,
extraction, recursion and capacities to the actual emitted text. The normal build completes
successfully (4,016 jobs), including all eight final clean-proof gates. The review script also
regenerates and compares its native data. This supersedes reliance on the renamed `LookupInputs`
variant for this artifact connection. The second original `LookupLegacy` has a scope certificate,
not this full split artifact certificate.

These are scope-pass, artifact-admission and numeric-resource proofs, not recursive instrument
equivalence. At this checkpoint the conservative scope checker did not certify additional loop
alpha-renaming. The subsequent D1 gate now checks it through `SourceNormalization`; see
[the current source coverage ledger](../../../FormalRV/Compile/SOURCE_COVERAGE.md).
The original Lookup artifact certificate does not itself derive general resource composition.

## Corpus and regression evidence

- The original Lookup compiler output passes the existing source/target replay at depths 0–3
  and three outcome streams. The source normalization also passes all 7,560 generic recursive
  replay comparisons, including local loops and moved call parameters.
- Global-capacity regression checks cover nested and ancestor calls, identity-looking loop
  actuals, fresh-name collisions, idempotence, and enclosing versus body scope. They retain
  the 61-measurement/21-data-qubit result and all raw-QEC rejection controls.
- The recursive cost rejection still catches nonstationary costs; diagnostics name the original
  `W`. Its 168 recurrence checks and second-rank source lowering pass.
- All **36 required QEC sources compile**. Eight positive artifacts were regenerated:
  Cuccaro, Gidney, both Lookup inputs, ModMult and all three Shor files. The final 51-source
  audit reports zero differing positive artifacts. All 15 historical controls are preserved.
  The two historical source-capacity refusals are now compile-and-preserve controls, because
  the source compiler repairs them; their archived invalid QEC files are not overwritten.
- The manifest-driven bound exporter now succeeds for all 36 positives, emitting **409** actual
  symbolic queries. The regenerated bound audit proves every query for arbitrary parameters,
  arbitrary tables and every reached iteration. Its census changes from 385 to 409; the generic
  resource inequality is unchanged. All four audit gates and the normal build pass.
- The complete native suite passes after the compiler repair (`m5-scope-native-final.log`).
  The subsequent export integration passes its native build, compact-plan controls, actual
  saved-file Lean checks and both resource-driver paths. The repaired artifact also regenerates
  identically after path normalization.

Logs under `compiler/_scratch`: `m5-original-lookup-scope.log`,
`m5-formal-renaming-final.log`, `m5-original-lookup-replay.log`,
`m5-scope-corpus-regenerate.log`, `m5-scope-corpus-final.log`,
`m5-scope-bound-export.log`, `m5-scope-corpus-bound-proof.log`,
`m5-scoped-artifact-module.log`, `m5-scoped-resources-closed.log`,
`m5-exact-driver-final.log`, `m5-scoped-driver-compact.log`,
`m5-original-lookup-split.log`. Earlier interrupted monolithic Lookup attempts are superseded
by this completed split build; they are not passing validation evidence.

## Closure status

The original Lookup acceptance and QEC-corpus blockers are closed. The former 96% estimate
and the mixed QEC/system completion list are superseded by the
[finite resource roadmap](../../../FormalRV/Compile/COMPLETION_PLAN.md). D1 original-source coverage, including loop
normalization, is now closed. D2 local contracts is also closed; see
[the local protocol record](../../../FormalRV/Compile/LOCAL_PROTOCOL_CONTRACTS.md). D3 symbolic resource composition,
D4 public integration and D5 release remain open. Historical QEC positive-source freshness was 36/36;
this is regression evidence, not a measure of completion of the resource theorem.
