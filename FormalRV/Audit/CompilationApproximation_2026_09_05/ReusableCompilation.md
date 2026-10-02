# Reusing compiler proofs for generated specifications

The reusable path derives a target quantum specification from proved local lowering rules and
the existing source specification. It also pins the actual source execution, compiler output,
and scoped target allocation. A client does not supply the enclosing target/source channel
equation or re-prove each gate identity.

The [descending-loop extension](DescendingLoops.md) now constructs all child packets from
checked coherent bodies and scalar layout bounds. Its saved-file spec endpoints support both
exact and approximate sources, including the written inherited-error continuity factor.
The separate `DescendingH` artifact reuses the Primer source proof and is paired with a proof
of all nine saved resource fields.

The [guarded extension](GuardedCompilation.md) adds nonzero-error runtime conditionals,
read-only record reuse, preserved ascending loops, structural source classicality, and writer
source-spec transfer. The automatic pending-run/call producer and complete Shor audits remain
unfinished; these are reusable composition rules, not a whole-compiler completeness claim.

The [checked-call extension](CheckedCallProducer.md) now builds child packets internally for
forward identity-placed calls to compatible exact coherent bodies. Actual lookups, arity,
formals, hygienic target substitution and fresh call scopes are pinned. The real parsed
`gidneyInterior(j + 1)` is certified for every natural `j`. Source-spec endpoints preserve an
inherited approximation allowance.

The [loop-call extension](LoopCalls.md) supplies source substitution through all loop forms
and resolved forward identity nested calls, plus an automatic Rz-loop call producer under
the explicit truncation policy. It proves the existing saved Primer `rzLadder` quantum row
under a call with compound symbolic arguments, reusing the proved source phase theorem.
The emitted allowance is `n * 2*pi/2^k`, and approximate-source transfer also retains the
source allowance with an explicit continuity ceiling. General target traversal and mixed
synthesis-aware run production remain unfinished.

The [structural producer](StructuralProducer.md) now constructs child proofs recursively for
checked exact runs, approximate Rz, sequences, ascending loops and nested forward identity
calls. One source-spec endpoint serves every admitted tree. The same `nparH` source theorem
and admission proof establish the actual saved Primer and DJ quantum rows; matching Shor
libraries reuse the generated row under explicit placement bounds. Differing or absent
saved contracts and LP2's repeated private destinations are exposed by separate checks.
A nested-call regression derives the loop-dependent error `sum i<n, 2*pi/2^(j+i)`.
That milestone still required explicit admission construction.

The [generated-obligation frontend](GeneratedObligations.md) now constructs the admission
tree for a conservative closed-region fragment. Program clients prove generated conditions
and reuse the source theorem. Actual enclosing targets guide saved call/loop bodies, so
renderer association is handled inside the shared producer. Complete open-run traversal,
the remaining structural forms and automatic symbolic error ceilings still remain.

**Current validation:** all **41 new frontend exports** passed with standard axioms only.
The aggregate passed **9,108 jobs** with remote caches disabled and full rehashing. At
**2026-09-08 02:59:20 UTC**, all **892 actual target inputs** matched both the checkout and
private snapshot. The **1,901-input manifest** also contains historical extras: two changed
in the checkout during this run, and neither is a target dependency. All private inputs
matched. The report retains those mismatches and records a successful milestone result:
[GeneratedObligations.validation.json](GeneratedObligations.validation.json).
Reproduce it with `validate_checked_calls.py --milestone generated-obligations` after the
documented snapshot/build workflow. This counts proof exports and build jobs, not programs.

**Previous validation:** the combined target passed **9,099 jobs** on 2026-09-07 UTC with
remote caches disabled and full file rehashing. All **43 new structural-producer exports**
were accepted with standard axioms only. At **21:19:12 UTC**, all **1,813 manifest inputs**,
including **883 actual target dependencies**, matched both checkout and private snapshot.
There were no missing/rejected exports, unresolved inputs or hash mismatches. See
[StructuralProducer.validation.json](StructuralProducer.validation.json) and
`validate_checked_calls.py --milestone structural-producer`. The preceding checkpoint is
preserved as `ReusableCompilation.before-producer.*`.

**Previous validation:** the combined target passed **9,091 jobs** on 2026-09-07 UTC, with
remote caches disabled and full file rehashing. All **34 new loop-call exports** were accepted
with standard axioms only. At **20:19:06 UTC**, all **1,797 manifest inputs**, including
**872 actual target dependencies**, matched both checkout and private snapshot. No mismatches
or missing/rejected exports were found. See [LoopCalls.validation.json](LoopCalls.validation.json)
and `validate_checked_calls.py --milestone loop-calls`. The preceding checkpoint is preserved
as `ReusableCompilation.before-loop-calls.*`.

**Previous combined validation:** the `ReusableCompilation` build passed **9,084 jobs** on
2026-09-07 UTC with remote caches disabled and full file rehashing, including the earlier
DJ/Grover and guarded regressions. All **24 new call exports** were accepted with standard
axioms only. At **19:23:35 UTC**, all **1,786 manifest inputs**, including **865 actual target
dependencies**, matched both checkout and private snapshot, with no mismatches. The reproducible
report is [CheckedCallProducer.validation.json](CheckedCallProducer.validation.json).
The previous guarded checkpoint (9,079 jobs, 54 new exports) and its cache-extra caveat are
preserved in [GuardedCompilation.validation.json](GuardedCompilation.validation.json) and
`ReusableCompilation.before-checked-calls.*`.
These numbers count proof exports/build jobs/input files, not certified programs.

The descending checkpoint (9,071 jobs, 1,763 matching inputs, 36 new exports) is preserved as
`ReusableCompilation.before-guarded.*`. Its generator's render/parse/resource checks and three
snapshot-helper tests passed at that checkpoint. The previous 9,062-job/1,737-input checkpoint is preserved under
`ReusableCompilation.before-structural.*`. The DJ/Grover baseline is documented separately in
[ComplicatedPrograms.md](ComplicatedPrograms.md).
This extension does not certify every corpus program or the QEC/system compilation stages.

## A small client recipe

1. **Pin the source and certify its local runs.** The scalar interval entry point is
   [`ScopedCheckedRunIntervals.correct`](../../QParamSpecPPM/ScopedCheckedRunIntervals.lean).
   It takes two executable checks: `RunCertificateProducer.check = true` checks supported
   syntax, evaluated data addresses, and distinctness against the retained-data prefix `D`;
   `backendCheck = true` checks that the actual merged rotations have closed exponents of
   depth at most three. Let `N = preparationCount (merged source)`. With zero-based root
   resource namespaces, the only resource inequalities are

   ```text
   D ≤ ancBase
   ancBase + N ≤ recordBase
   recordBase + 3*N ≤ workspace
   workspace < dim
   ```

   All addresses are evaluated in the current scalar/array environment. Source elaboration
   fuel and target fuel at least `merged.length + 16` remain explicit. The theorem derives
   actual `Circ.toQParamPPMAST` success, `ScopedInterpretation.denoteExact` success, and the
   zero-error bound. There is no `Ready`, per-item layout, matrix, aggregate frame,
   preservation, continuity, compiler-pin, or scoper-pin premise. The maximal merge is
   unchanged. Its clean input pool contains the shared workspace and the record interval
   `[recordBase, recordBase + 3*N)`; preparation ancillas are reset by their local gadgets.

   For a run inside a larger structure, use `ScopedCheckedRunIntervals.layout` and feed its
   derived fields to [`ScopedCheckedRun.packet`](../../QParamSpecPPM/ScopedCheckedRun.lean).
   The layout theorem also supports arbitrary current preparation and record bases, using
   their evaluated physical start addresses in the same four inequalities. The lower-level
   packet retains a finite `Ready` interface for other layouts. The older
   `CheckedRunCompilation` endpoint remains available for the raw allocated flush; its
   reserved addresses must not be identified with compact scoped addresses without proof.

2. **Compose the original structure.** A
   [`ScopedProgramComposition.Packet`](../../QParamSpecPPM/ScopedProgramComposition.lean)
   bundles source execution, actual allocation, and the local approximation/resource capsule.
   Use `Packet.seq` and `Packet.forRange`; the right-associated ascending loop has a
   [`ScopedProgramLoops`](../../QParamSpecPPM/ScopedProgramLoops.lean) adapter.
   Descending loops require its stronger `BackwardPacket`, which also preserves earlier
   unused private intervals. `ScopedCheckedRunBackward.packet` now derives that contract
   from scalar floors and the existing exact run proof. For a descending loop with an
   admitted coherent body, `ScopedCheckedRunLoops.forRangeDown` constructs every child
   packet and the unconditional allocator body pin, including zero trips. It also handles
   the actual printer-normalized body. `ScopedCheckedLoopSpec.exact_artifact` and
   `approximate_artifact_ceiling` connect it directly to a source spec and saved artifact.
   [`ScopedProgramBranches`](../../QParamSpecPPM/ScopedProgramBranches.lean) supplies
   `Packet.embed`, `Packet.call_placed`, and parameter-guarded `Packet.ite`. Instantiate
   one body packet at each symbolic ordinal, with the actual cursor and resource pitch.
   `ScopedCheckedRun.packet` already supplies the run's interval resource capsule;
   [`ScopedHCompilation.packet`](../../QParamSpecPPM/ScopedHCompilation.lean) is a complete
   reusable H leaf. [`MeasurementPacket.packet`](../../QParamSpecPPM/MeasurementPacket.lean)
   handles ordinary retained-record measurements without consuming a private PPM record.
   [`ScopedPrimitiveRotation.certified`](../../QParamSpecPPM/ScopedPrimitiveRotation.lean)
   joins actual scoping, allocation, and the generic depth-zero through depth-three rules,
   including both T signs. [`ScopedRunAllocation`](../../QParamSpecPPM/ScopedRunAllocation.lean)
   folds these rules over arbitrary-length actual merged runs while keeping the raw site
   counter and compact preparation counter separate. A positive T reserves three raw sites
   and prepares two scoped sites. [`ScopedRunAccounting`](../../QParamSpecPPM/ScopedRunAccounting.lean)
   proves the final record cursor advances by three times the actual preparation count,
   for arbitrary scalar/array environments, including zero-origin specializations.
   Frames are applied at local endpoints; resource maps must preserve the
   retained data marginal. Cleanliness and fresh VM reservations remain explicit.

3. **Reuse the source proof.** For an exact source, apply
   [`ScopedExactSpecTransport.compiled_spec`](../../QParamSpecPPM/ScopedExactSpecTransport.lean)
   to its existing `Meaning.specTriple`. Under the parsed binders, the client supplies only:
   `post.err = none`, definition-aware compiler-budget well-formedness, a clean initial
   resource pool, the derived error bounded by the written expression, and postcondition
   wire bounds. `PostconditionLocality` derives writer/general-ket frame locality internally.
   [`InputLocality.input_clean`](../../QParamSpecPPM/InputLocality.lean) derives input
   cleanliness from bounds and disjointness from the interpreted input assertion's wires,
   for general writer and ket syntax; clients need not re-prove a superposition argument.
   The `_resolved` endpoint also pins the actual synthesis-policy resolution.

   For a whole coherent run, [`ScopedCheckedRunSpec.exact_source`](../../QParamSpecPPM/ScopedCheckedRunSpec.lean)
   combines steps 1 and 3. Supply the two checks, four intervals, the existing source proof,
   and the specification input checks. It constructs the packet and compiler/scoper pins
   internally. `approximate_source` has the same interface for a previously approximate
   source, with the explicit inherited-error continuity bound. Neither endpoint takes a
   target command or target correctness premise. These shortcuts conclude the emitter's
   quantum-row AST; a saved artifact still needs its body, definitions, and row pins.

4. **Name the emitted row.**
   [`SpecErrorSurface.annotate`](../../QParamSpecPPM/SpecErrorSurface.lean) reparses both rows
   and returns an `Emission` proving their exact clause/error transformation. Apply
   [`ScopedEmittedSpecTransport.emitted_spec`](../../QParamSpecPPM/ScopedEmittedSpecTransport.lean)
   or `_resolved` to conclude the quantum specification of `emission.target.block` itself.
   Parameter bindings, definition fuel, resource counts, classical assertions, and outcome
   probabilities retain their corresponding proof obligations; preserving their text is not
   a semantic proof of those columns.

   **Concrete front-end boundary:** the generic `Emission` theorem is checked, but the current
   partial parser cannot be reduced by the kernel to construct a concrete `Emission` through
   `decide`. Concrete clients therefore use the existing checked parse/reflection front end
   to materialize source and target ASTs, then prove their transformation by kernel-checked
   structural equality. As with `prog_env`, the parser and reflector remain the explicit
   front-end trust boundary; no native decision procedure is a mathematical proof premise.

These are compositional APIs, not yet a proof-producing traversal of every whole source AST.
The run checker deliberately refuses structural nodes such as calls, loops, measurements,
and classical feed-forward. Their orchestration must use the structural adapters. Its exact
primitive backend requires each merged exponent to be closed and its depth at most three;
acceptance of source `Rz` syntax alone does not certify arbitrary-angle synthesis.

## Errors that must be written and proved

Let `Ec` bound the packet's compiler discrepancy, `Es` be the authored source quantum error,
and `LJ` be the proved inherited-error amplification. The generated quantum allowance is

```text
Etarget = Ec + LJ * Es
```

The norm is the full-register L2 operator norm, scaled by the input density norm. Channel
contractivity is not assumed. For already approximate sources,
[`ScopedApproximateSpecTransport`](../../QParamSpecPPM/ScopedApproximateSpecTransport.lean)
canonicalizes the source comparison state using the existing `forgetRest` map on the private
pool. This preserves the postcondition, makes that comparison state clean, and fixes the actual
clean source output. It is only a proof-witness construction: **no reset is inserted into the
target program**. If the packet bounds resource-map continuity by `B`, the written `LJ` must
cover `B * ExactChannelBounds.factor (resetChain dim pool)`. Postcondition wire bounds replace
an arbitrary per-program semantic preservation premise; the original comparison state need
not be clean. For exact sources, `Es = 0` and the exact-source endpoint needs no additional
continuity or semantic locality proof from the client.
[`ResetAmplification.resetChain_factor_le`](../../QParamSpecPPM/ResetAmplification.lean)
provides the explicit ceiling `2^|pool|` for this witness-reset factor when its wires are
in range, reusing the actual X-unitarity and projector norm bounds.

For an admitted coherent run,
[`PrimitiveAmplificationBounds.checkedRun_reset_le`](../../QParamSpecPPM/PrimitiveAmplificationBounds.lean)
derives a ceiling `576^N * 2^(1+3*P)` for the actual inherited-error amplification
from the same two executable checks and four layout
inequalities. Here `N` is the merged rotation count and `P` is its actual preparation count.
The local ceilings are 8 for a quarter rotation, 72 for positive T, and 576 for negative T.
These bound the existing resource maps; no channel contractivity is assumed. The bounds can
grow quickly, so tighter supplied bounds remain useful. `ScopedCheckedRunSpec.approximate_source_ceiling`
uses this result directly: its input checks compare a scalar expression with the written
continuity, with no per-program matrix-norm computation.

For `N` local steps, the existing recurrence is

```text
e_next = L_local * e_prefix + error_local * K_prefix
K_next = K_local * K_prefix
```

[`ErrorBudgetComposition.errorFoldL_zero_le`](../../QParamSpecPPM/ErrorBudgetComposition.lean)
proves `e_total ≤ A^N * sum(error_local)` from `A ≥ 1`, nonnegative local errors, and
`0 ≤ K_local,L_local ≤ A`. The module also provides local written-budget domination, the
uniform bound `A^N * N * delta`, and `ampFoldL_one_le` for continuity products. A plain error
sum requires proved nonamplification; `bare_sum_rejected` demonstrates failure without it.
These results keep loop lengths symbolic. The emitter does not assume the ceiling hypotheses.

Keep the three allowances distinct:

| Written quantity | Meaning and required connection |
| --- | --- |
| Resource `synthEps` / generated `Error_unit(...)` | Compilation-resource expression. Its domination of the derived compiler error must be proved; a sum of synthesis requests is not automatically a channel bound. |
| Quantum `within ||.|| <= ...` | Total `Ec + LJ*Es`, linked by `SpecErrorEmission.TotalErrorMatches`; authored source error is not silently added to resource `synthEps`. |
| `within probability <= ...` | Authored probability allowance plus a proved compiler readout allowance. `SpecErrorProbability.emitted_outcomes` transfers the whole outcome conjunction. It requires actual readout closeness. |

The surface may propose `2^(2*dim) * Ec` for basis-writer readout inputs; normalization and
readout bounds still need proofs. Other inputs require an explicit readout factor.
`ErrorDefinitions.Resolved` checks generated function references, arities, bound inputs, and
evaluation fuel. It does not establish their numerical budgets. Existing `within` clauses are
combined, never overwritten or duplicated, and source semantic clauses are preserved.

The eight same-file labels are `source-spec`, `parameter-bindings`, `execution-pins`,
`local-compilation`, `clean-resources`, `local-frame`, `error-budget`, and `preserved-clauses`.
**They declare obligations. Printing or parsing all eight does not prove them.**

The source parser now retains an authored `ensures ... within ||.|| <= E` in `Assertion.err`.
Both source and target readers reject approximate `assumes`; input preparation has no such
semantics. The target reader also rejects misplaced bounds before stripping annotations,
closing a bug that could move an input budget onto the postcondition. The focused controls
are [SourceApproximationParsing](SourceApproximationParsing.lean) and
[TargetApproximationPlacement](TargetApproximationPlacement.lean).

The Lean and OCaml source-spec slicers now ignore blank and comment-only lines without
ending the current block. Previously an unindented blank line in `MeasAdder.prog` cut off
its quantum clauses. [SourceSpecSlicing](SourceSpecSlicing.lean) checks the actual retained
row against the whole-source parser; the OCaml regression checks the same source text.
Existing corpus artifacts are not changed automatically by fixing an emitter.

The [OCaml annotation repair](MultilineQuantumEmission.md) collects complete logical
clauses before adding a budget, preserves inline binders and wrapped suffixes, and
parenthesizes compound continuity expressions. It also adds the compiler's readout
allowance to an existing probability allowance instead of retaining that old allowance
alone. Independent Lean recurrence checks passed on five affected Shor/paper source rows,
the actual `1/16` approximate source, and focused rejection controls. These checks validate
emission; the numerical continuity and compiler bounds still require their semantic proofs.

The existing `parity: 1`/`embedding` fields describe the BaseCom interpreter's restored-clean
parity workspace. They are not SSA syndrome handles or a proved physical VM syndrome budget.
Prepared-ancilla handles and private measurement records are freshened separately. The
executable QEC route allocates its own measurement helpers. This quantum compiler proof
does not establish QEC/system resource sufficiency.

## Examples and remaining coverage

- [`NparHMechanical.compiled_spec`](../../Examples/Primer/NparHMechanical.lean) is the small
  parametric client: one H packet, the preserved `n`-iteration loop, and the existing source
  superposition theorem. Its explicit VM embedding is `base + 13*n < dim`; its compiler error
  is zero. It includes a nonvacuity witness. This proves the actual compiler/scoped result,
  separately from the existing full proof of the pre-existing printed Primer artifact.
- [`MeasAdderIntervalRun.correct`](MeasAdderIntervalRun.lean) certifies the actual parsed
  `gidneyInterior` four-gate run through production compilation, resource scoping, and
  allocation, retaining its merge. It requires `i ≥ 1` and the four scalar inequalities
  above with `D = 3*i+5`; it supplies the source check, backend check, and both fuel bounds
  internally. No `Ready` or per-item premise remains. Its `canonical` theorem provides
  valid placements for every `i ≥ 1`: ancillas start at `D`, records at `D+N`, workspace
  at `D+4*N`, and dimension is `D+4*N+1`. The older `MeasAdderScopedRun.packet` remains a
  lower-level client for custom layouts. These are actual generated-run certificates,
  not the full measured-adder specification or pins of a printed artifact.
- [`MeasAdderMechanical.compiled_spec`](MeasAdderMechanical.lean) adds the actual parsed
  `gidneyInterior` quantum row. It reuses `gidneyInterior_correct` from the existing source
  proof and applies `ScopedCheckedRunSpec.exact_source` once. The remaining input work is
  scalar layout and band bounds under the actual `x` binder; the four-gate quantum proof
  and all local allocation/frame proofs are reused. This is still a subgadget result.
  [`MeasAdderMechanicalArtifact.compiled_spec`](MeasAdderMechanicalArtifact.lean) connects
  that result to the separately generated [saved artifact](MeasAdderMechanical.qppm),
  pinning its executable, definitions, semantic row, and actual resource scoping. Sequence
  reassociation by the renderer is handled by the reusable `ScopedNormalizedExecution`
  theorem; clients do not unfold the full allocator again.
  [`MeasAdderMechanicalResources.compiled_spec`](MeasAdderMechanicalResources.lean) derives
  those four placement inequalities from `Fits` of the resource column actually read from
  the saved file. The row declares 28 preparation ancillas, 84 private records, one restored
  workspace wire, and the capacity `3*i+118 <= dim`, alongside the proved counts
  `meas=56`, `frame=58`, `magicT=7`, and `synthEps=0`. The copied source requirements alone
  do not guarantee this capacity. The proof admits every `i >= 1` at `dim=3*i+118` and
  rejects the source-only `i=1, dim=8` placement. All nine resource fields and the actual
  saved quantum row are checked; this remains a selected-gadget result.
  [`ReservedCostFold`](../../QParamSpecPPM/ReservedCostFold.lean) avoids expensive reduction
  of path-selection closures by proving an equivalent reservation counter and record-width
  fold. The client materializes its finite instruction tree once and proves a separate
  kernel equality to the actual compiled/scoped body before using those folds.
- [`GidneyQftStagePacket.compiled`](GidneyQftStagePacket.lean) pins the actual Gidney 2025
  `gQftStage` body and derives H followed by retained measurement from two local packets.
  Its record is exactly `c[mb]`, without a private-record-base shift. The zero-error theorem
  has only scalar layout premises; a `dim=15` witness separates the retained record, three
  H ancillas, nine private records, and parity workspace. It does not invent a source spec or
  prove subsequent feed-forward correlations.
- [`RzTruncationPacket`](../../QParamSpecPPM/RzTruncationPacket.lean) proves the explicitly
  selected `Synthesis.truncate` implementation for a symbolic Rz request. Its local error is
  `2*pi/2^j`, with unit amplification. [`RzLadderPacket.packet`](../../QParamSpecPPM/RzLadderPacket.lean)
  preserves an `n`-iteration loop and derives total error `n*2*pi/2^j` for arbitrary runtime
  `j`. Actual compiler, policy-resolution, and scoping pins are checked; this is a proved
  truncation policy, not a proof of every synthesizer implementation.
- [`RzLadderMechanical.compiled_spec`](../../Examples/Primer/RzLadderMechanical.lean)
  reuses the existing Primer source phase theorem through that loop packet, with the
  scalar embedding condition `q + 1 < dim`. Its `parsed_target_spec` concludes the actual
  parsed target quantum row. The written `n*synthEps[j+1]` is evaluated in the explicit
  specification context and proved equal to the derived nonzero `n*2*pi/2^j` allowance.
- [`ScopedInheritedRz.compiled_spec`](ScopedInheritedRz.lean) exercises the approximate-source
  endpoint on a real additional compilation pass. Its paired
  [source](ScopedInheritedRz.prog) and [target](ScopedInheritedRz.qppm) files are parsed and
  pinned, including their bodies, definition environments, quantum rows, and parameter context.
  The existing source phase theorem supplies an explicit `1/16` allowance; the compiler's
  truncation packet adds `n*2*pi/2^j`. The proved singleton reset ceiling supplies `LJ = 2`,
  producing the saved row's `n*synthEps[j+1] + 2*(1/16)`. A `q=0,n=1,j=4,dim=2` witness
  satisfies the actual source requirement. The positive source allowance need not be a
  realized source error. `written_error_below_one` also proves that this witness's saved
  total allowance is positive and below one. The theorem concludes the quantum column,
  not all eight columns.
- [`RetainedConditionalFrame`](../../QParamSpecPPM/RetainedConditionalFrame.lean) proves
  the local exact feed-forward step. `ClassicalAt` means the existing dephasing channel fixes
  the full density operator; correlations with retained data are unrestricted.
  `recorded_measurement_classical` establishes it for an actual measurement into a fresh
  record. `frameClosed_on_classical` then permits that record inside the retained marginal,
  and `conditional_retained_marginal_of_fresh` derives equality for the actual conditional
  commands from the child lowering/frame proof and source wire freshness. It supplies no
  enclosing conditional channel premise and does not weaken the all-input capsule contract.

The earlier [actual-parser census](shor-producer-coverage.log) covered 154 units across
Cain–Xu, Gidney 2025, and Gidney–Ekerå 2021 at that census's inputs. All compiled symbolically;
only seven entire units were coherent runs. This is historical coverage, not a certificate
for the current checkout: the refreshed source-clause census rejects the current GE2021
source at `GE2021.shared.prog:1454`, where a late `define geModStep` follows gadget/spec
blocks. Completing the semantic certificates also still requires:

- **Measurement correlation and `cif`:** Gidney's `gQftStage` measures a record that
  `gQftMeasure` reads on both sides of an adder. The shared classical outcome must survive
  composition. `GuardedRegionComposition`, `ScopedGuardedPacket`, `ScopedGuardedLoops`, and
  `ClassicalExecution` now supply the generic nonzero-error and retained-correlation rules,
  including structural source invariants and repeated-read compatibility. Integrating these
  rules into the automatic pending-run/call producer and the actual Shor program remains work.
- **Recursive QROM calls:** `unaryQROMSegCoh` in Cain–Xu and GE2021 needs checked recursive
  orchestration, call fuel, and fresh scopes through the actual eager scoped inliner.
- **Symbolic-angle synthesis:** `gGradientPrep`, `cxIQFTRead`, and `gIdealIQFTRead` require
  selecting and integrating proved synthesis-policy implementations with explicit errors and
  resources. The arbitrary-angle truncation leaf is available; a different synthesizer needs
  its own local theorem, and controlled-angle runs still need the corresponding composition.
- **Whole-AST orchestration:** assemble existing run, loop, placement/call, and branch rules
  with the actual parsed programs and discharge their resource recurrences. Local adapters
  alone are not a whole-program certificate.

There is no additional generic-control blocker in this census: all eleven `ctrl` nodes are
the supported controlled-`Rz` form. Their symbolic angles can still require synthesis proofs.

The separate [source-clause census](SourceClauseRetentionCensus.md) uses the actual parsers
on 19 mapped Examples source/target pairs. Of 119 complete source rows, 102 retain both
quantum clauses, 16 omit both, and one target row fails parsing. These are presence checks,
not proof counts. The missing clauses affect the saved MeasAdder and Lookup files; the
shared slicer fix does not retroactively repair those files. The Shor target failure is
an error suffix placed before a multiline assertion ends. The ModMult source fails parsing
and is excluded from those row counts. The refreshed paper-lane results admit 26 complete
Gidney 2025 rows (24 retained, two target parse failures) and 35 Cain–Xu rows (33 retained,
two target parse failures). GE2021 contributes no admitted rows because of the current
source parse failure; its previous counts are explicitly historical in the report.

The combined proof target, from a coherent Lake root, is:

```powershell
$env:LEAN_NUM_THREADS='2'
lake build FormalRV.Audit.CompilationApproximation_2026_09_05.ReusableCompilation
```

This session checked a private workspace at
`C:/Users/yezhu/.codex/scratch/FormalRV-complicated-build-20260906`. To refresh that existing
workspace, run the following from the source Lake root, then run the build command above
from the private Lake root:

```powershell
python FormalRV/Audit/CompilationApproximation_2026_09_05/snapshot_reusable.py C:/Users/yezhu/.codex/scratch/FormalRV-complicated-build-20260906
```

After the build, check both sides from the source Lake root:

```powershell
python FormalRV/Audit/CompilationApproximation_2026_09_05/snapshot_reusable.py --verify
```

The [build log](ReusableCompilation.build.log), [input manifest](ReusableCompilation.sources.json),
and [final hash check](ReusableCompilation.source-check.json) record this result. The manifest
also includes supplementary emitter/generator inputs and the earlier baseline snapshot;
membership alone does not mean a module was built by this target. The helper stamps the
private reader modules with their external-file dependency hashes to invalidate stale reflected
syntax when a `.prog` or `.qppm` changes. Source proof files are unchanged by those stamps.

The production Lean emitter's own guards also passed through
`lake env lean -M8000 scripts/EmitQppmExamples.lean`, without `--run` or corpus writes.
The separate OCaml emission and independent Lean recurrence checks are recorded in
[MultilineQuantumEmission.md](MultilineQuantumEmission.md). No claim of whole-program
semantic correctness follows from those frontend checks.
