# Latest compiler milestone — four pure-frame Pauli-ladder programs, 2026-09-12 UTC

**Eight canonical Example program endpoints now combine input specs with compiler correctness
and their admitted resource contracts: DJ, Grover, PauliCall, Lookup, and the four remaining
Pauli-ladder programs `Pauli`, `PauliSeq`, `PauliLoop` and `PauliCond`.** This
milestone adds four small pure-frame programs, not four algorithms: they were chosen because
the general producer already covered their leaf, sequence, loop and parameter-branch shapes on
the `PauliCall` route, so the transfer is mechanical reuse. There is still no complete
whole-program endpoint for any of the three Shor audit targets.

Each `<Rung>Specification.verified_program` takes the original parsed `.prog` program spec as
its only semantic premise and concludes, for one saved program, one parameter environment and
one actual scoped target execution: an actual source execution, the actual
`ScopedInterpretation.denote` value, the saved full assertion and outcome columns (completed by
`SpecificationCompletion`), the saved legacy operation row with zero synthesis error (reusing
`PauliLegacyRows`), and zero-capacity VM admission. Explicit conditions are `0 < D`, `1 < D`,
`n ≤ D`, `n ≤ D` respectively, plus `D < dim` for the general interpreter's parity wire. Each
file carries a `positive_admission` witness; the `93` witness exercises both branch polarities.

`PauliLadderSources` discharges the source premise of all four from the existing
`Examples/<Rung>/Proof.lean` theorems by pinning the actual `elabAt`/`toBaseCom` execution to
the command those proofs are stated about (through `toBaseCom_unrollAsc` for the loops), so
`pauli_program`, `seq_program`, `loop_program` and `cond_program` have no semantic hypothesis.
The compiler endpoints are unchanged by that file.

Two things did not transfer verbatim from the call route and are recorded for reuse: a
straight-line program's generated conditions contain the reduced Boolean gate check
(`qppm_decide_true` / `qppm_and_true`, then `change Nat.succ _ ≤ D`), and its scoped body is a
single `frameP` leaf or an `app`, not a fold, so `AccessSummary` is discharged directly. The
`Band.one` wire set must be unfolded with `SExpr.evalF, toN, toI`; the `evalF_lit_any` route
leaves `toI 0` stuck.

**Concurrent change:** during this milestone another session edited
`Audit/Gidney2025/Gidney2025.prog` (readout spec binders/`assumes`/`outcomes`) without
regenerating the `.qppm`; `GidneyReadoutSpecs.preserved_fields` is now false as stated and the
19-module retained Gidney readout chain above it does not build. This aggregate and its
validator list exclude exactly that chain and keep every other module of the previous
`lookup-complete-program` list. Nothing in that chain was edited here. `PauliLadderPrograms.md`
records the details.

Validation: `PauliLadderPrograms` passed **9,296 jobs**. The validator accepted
**695 tracked declarations**, including **78 newly added declarations**, with no
missing/rejected exports or unrecorded target inputs. **21 audit tests pass**. The final source
check at `2026-09-12T03:45:49Z` matched **1,122 inputs** (1,071 Lean modules, 58 stamped
readers); validation succeeded at `2026-09-12T03:46:34Z`. Evidence is in `PauliLadderProgramsEvidence/`
(`Initial.build.log` through `Fourth.build.log` are the earlier builds; the first exposed the
Gidney breakage and the two straight-line proof shapes). The 110 declarations of the excluded
Gidney chain are not re-validated. No CLI build from this milestone remains active.

**Still open:** the other Example programs with measurements (`primer` is a gadget library
with no `program` block; `LookupLegacy.qppm` and its source `LookupLegacy.prog` carry no
`assumes`/`ensures`, so there is no quantum column to transfer there), `MeasAdder`, full
three-Shor program integration, regeneration of the Gidney readout artifact and its retained
chain by that lane's owner, and general automatic construction of all caller, approximation,
and printed resource/SSA/capacity obligations.

# Previous compiler milestone — complete Lookup program spec transfer, 2026-09-11 UTC

**Four canonical Example program endpoints now combine input specs with compiler
correctness and their admitted resource contracts: DJ, Grover, PauliCall and Lookup.**
This milestone adds one complete program, not sixteen programs. The source semantic
theorem remains assumed, and VM layout/capacity conditions are explicit. There is
still no complete whole-program endpoint for any of the three Shor audit targets.

`LookupSpecification.verified_program` joins the canonical saved `Lookup.qppm`
full assertion/outcome columns, its retained operation row and zero synthesis error,
and actual physical-record SSA/read-before-write/capacity admission. It constructs
an original source execution and an admitted target execution. The `family` endpoint
discharges compiler geometry for every depth and width; the input helper proves
the parsed source precondition for positive sizes and a supplied bounded table.
All parameter and array entries are bound consistently between program and spec.

The execution boundary is explicit: capture-avoiding instantiation of the saved
parametric target, then closed recursive scoping and fresh allocation. The source
is related back to its original uninstantiated parsed program. This does not claim
that an interpreter requiring closed recursion tests accepts the raw symbolic root.

`SpecificationCompletion` is a reusable full-assertion/outcome adapter for specs
with no separate classical-register conjunct and `outcomes none`. It preserves the
same comparison state and error bound. PauliCall now reuses it without changing
its theorem signatures. `LookupApproximateSpecification` applies it to arbitrary
inherited source errors and to the already saved explicit-error audit artifact.
The conservative total allowance is `576^sites * 2^(1+slots) * sourceError`; the
canonical Lookup row is exact. No state-vector algorithm proof was reimplemented.

Validation: `LookupCompleteProgram` passed **9,311 jobs**. Its aggregate includes
the previous DJ/Grover/PauliCall endpoints and retained Shor work. The validator
accepted **727 tracked declarations**, including **16 newly added declarations**,
with no missing/rejected exports or unrecorded target inputs. **21 audit tests pass**.
The final source check at `2026-09-11T02:16:58Z` matched **1,096 inputs** (1,065 Lean
modules, 42 stamped readers); validation succeeded at `2026-09-11T02:17:04Z`.
Evidence is in `LookupCompleteProgramEvidence/`; scope and formulas are documented
in `LookupCompleteProgram.md`. An initial successful build detected concurrent
Gidney source edits; the snapshot was refreshed and affected proofs rebuilt before
this final successful audit. No CLI build from this milestone remains active.

**Still open:** the other Example programs, alternate `LookupLegacy.qppm`, full three-Shor
program integration, and general automatic construction of all caller, approximation,
and printed resource/SSA/capacity obligations. The admitted theorem does not add
physical-capacity fields to the legacy saved operation-count row.

# Previous compiler milestone — retained readout calls and caller cursors, 2026-09-11 UTC

`GidneyReadoutCallTransport.original_source` now transfers the original QParam
quantum/outcome proofs to the actual saved retained readout call, with its parsed
target semantic/resource rows and one physical-SSA/capacity/VM execution witness.
The existing strided layout theorem is reused. The source and target calls remain
explicit syntax; `GidneyReadoutCalls.generated` checks their actual compiler
definitions, parameter binding, scoping and local compilation conditions.

`GidneyReadoutCursor.packet` constructs the quantum compiler certificate after
arbitrary incoming natural ancilla and private-record cursors `a` and `r`, with an
arbitrary existing classical binding map `cm`. It returns exactly `cm` and advances
MX records by `9*W` and ancillas by `3*W`; MZ advances neither. The explicit workspace
condition is `D+a+12*W+r < dim`, with private-record base `D+a+3*W`. Local frames and
clean-resource guarantees come from the existing producer. No target packet is a
client premise. This does not alone prove the enclosing program's SSA admission.

`GidneyReadoutCallBudgets` accepts all four caller arguments as arbitrary `GExpr`s
and uses actual caller evaluation and first-match library lookup. It proves the
retained resource budget and constructs a finite resource execution. Bounds are
`7*W` measurement/frame operations for MX, `W` for MZ, and zero T consumption.
`source_arguments` separately proves actual source-call parameter evaluation.
Resource execution is not a quantum-execution or capacity certificate.

The approximate-source call endpoint preserves `continuity * inheritedError` via
`SpecErrorEmission.block none continuity input`. The source's error is not erased
and an approximate source is not used to prove the old exact saved row. Automatic
continuity admission still remains open. The source-spec wrapper now reuses the
proved scoping equation rather than expanding the interpreter; its focused build
took 16 seconds. Existing theorem signatures and semantics were preserved.

**Still open:** whole-program Examples/three-Shor integration; joining the general
caller-expression source/budget facts to target substitution at enclosing quantum
call sites; automatic inherited-error ceilings; corpus-wide printed SSA/capacity
admission; and remaining unconnected specification columns. The quantum endpoint
currently supplies a formal-parameter call template and a caller-cursor packet,
not a certificate for every enclosing call in a complete Shor program.

Aggregate: `GidneyRetainedAdmission`. Details: `GidneyRetainedAdmission.md`.
Evidence: `GidneyRetainedAdmissionEvidence/`. **4,287 successful build jobs**,
**690 accepted tracked declarations (29 new)**, **21 passing audit tests**, and
**966 matching dependency inputs** (945 Lean modules, 20 stamped readers).
All 965 target inputs are recorded. No missing/rejected exports, mismatches,
unresolved literal paths, or unrecorded target inputs. The Gidney source changed
since the prior checkpoint; its reflected declarations were rebuilt and checked.
Source verification: `2026-09-11T01:12:26Z`.
Validation: `2026-09-11T01:12:31Z`.
No CLI build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — symbolic strided readout admission, 2026-09-11 UTC

The two Gidney2025 readout gadgets no longer require the special placement
`base=0`, `stride=1`, `cb=W`. `GidneyReadoutPlacedRows.original_source`
transfers the original QParam quantum and outcome proofs to the actual saved
quantum/outcome/resource rows for arbitrary positive strides and disjoint
data/output placements. Public records may be before, after, or between data
wires. Width, both offsets, stride and capacity remain explicit parameters.

`GidneyReadoutLayout.Layout` records `base+stride*W <= D`, `cb+W <= D`, and
pairwise data/output disjointness. Private allocation starts after the
protected endpoint `D`; the chosen syndrome wire is `M=D+12*W`, with `M<dim`.
The data endpoint is a conservative allocation condition, not a claim of
admission at every smaller dimension accepted by the source.

The existing compiler producer and local frame rules supply the semantics.
`ClosedProductionExecution` is the reusable join of quantum transport,
actual scoping/allocation/interpreter pins, physical record SSA/capacity,
and path-sensitive VM admission at arbitrary public origins. Its exact and
approximate source endpoints preserve existing compiler/spec meanings.
`qppm_prepare_closed` exposes remaining arithmetic goals for quantified
layout reasoning; `qppm_solve_closed` retains its complete-discharge API.
Existing proof statements and per-program execution structures are preserved.

The public output indices are distinct and zero-origin relative to `cb`,
with lossless reconstruction of physical addresses. Private VM handles
already start at zero. Legacy operation bounds are independent of stride:
MX measurement/frame counts are bounded by `7*W`, MZ by `W`, and both have
zero T consumption and compiler error. The arbitrary-source approximation
interface still retains nonzero inherited error with explicit continuity
obligations; no nonzero error is converted to zero.

`GidneyReadoutPlacements` provides parametric layouts before/after the data
and with interleaved public records. `shor_release` supplies the
`base=registerBase+1`, `stride=3` form used by Shor release calls.
The old contiguous environment and `14*W` workspace are recovered exactly.

**Still open:** whole-program integration of the three Shor artifacts and
other Examples; automatic inherited-error continuity admission for these
readouts; corpus-wide printable SSA/capacity declarations; and remaining
unconnected specification columns. This closes the readout placement
restriction, not the enclosing callers or a complete Shor file.

Aggregate: `GidneyStridedAdmission`. Details: `GidneyStridedAdmission.md`.
Evidence: `GidneyStridedAdmissionEvidence/`. **4,281 successful build jobs**,
**661 accepted tracked declarations (38 new)**, **21 passing audit tests**,
and **960 matching dependency inputs** (939 Lean modules, 20 stamped readers).
All 959 target inputs are recorded. No missing/rejected exports, mismatches,
unresolved literal paths, or unrecorded target inputs.
Source verification: `2026-09-11T00:08:19Z`.
Validation: `2026-09-11T00:08:24Z`.
No CLI build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — Gidney2025 readout compiler admission, 2026-09-10 UTC

The actual `mxDescending` and `mzDescending` gadget bodies and saved rows in
`Audit/Gidney2025/Gidney2025.prog` and `.qppm` now have a combined
source-spec endpoint. `GidneyReadoutOutcomes.original_source` takes the
original QParam quantum and outcome theorems and returns the actual saved
execution, its parsed quantum and outcome columns under the target's own
definition table, its legacy operation-count row, and zero compiler error.
The execution carries physical record SSA/capacity and path-sensitive VM
access admission. No target semantic theorem or resource witness is a
client premise.

This family quantifies over every natural width `n`, including zero, with
`W=n`, `base=0`, `stride=1`, `cb=n`, and `14*n < dim`. The MX private
physical records include all reset-generated records: `9*n`, compared with
`6*n` printable private outcome handles. Its ancilla capacity is `3*n`.
The MZ gadget consumes neither private outcome handles nor ancillas.
Saved measurement/frame bounds are `7*n` for MX and `n` for MZ.
Public handles have distinct zero-origin indices relative to their explicit
placement offset, with lossless reconstruction of the physical addresses.

The existing compiler producer, retained-frame capsule, exact source
transport, outcome transport, resource fold and access checker are reused.
The conditional reset's frame is discharged locally; external guards are
empty. `SpecInputCongruence` and `SpecOutcomeInputCongruence` prove the
source's explicit zero output band equivalent to the target's canonical
zero background, while preserving approximation annotations.
`ExactResolvedSpec` bridges absent-error rows to the original QParam meaning.
It cannot discard a nonzero error. The general `approximate_source` endpoint
keeps continuity-times-inherited-error, with its scalar/spatial obligations
explicit; an automatic nonzero-error ceiling for this new family is still open.

**Still open:** integration into the complete three Shor programs and other
Examples, arbitrary legal strided placements, corpus-wide printable
SSA/capacity declarations, and remaining unconnected specification columns.
This checkpoint covers two actual gadget families; it does not add a fully
verified whole Shor file. Reuse this source-spec/execution join when attaching
the readout calls to their callers.

Aggregate: `GidneyReadoutAdmission`. Details: `GidneyReadoutAdmission.md`.
Evidence: `GidneyReadoutAdmissionEvidence/`. **4,274 successful build jobs**,
**623 accepted tracked declarations (43 new)**, **21 passing audit tests**,
and **953 matching dependency inputs** (932 Lean modules, 20 stamped readers).
All 952 target inputs are recorded. No missing/rejected exports, mismatches,
unresolved literal paths, or unrecorded target inputs.
Source verification: `2026-09-10T22:50:02Z`.
Validation: `2026-09-10T22:50:05Z`.
No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — whole-program Lookup admission, 2026-09-10 UTC

The actual saved Lookup root now has a combined source-spec endpoint for
quantum approximation, physical record SSA/capacity, path-sensitive access,
ancilla reservations, and the saved retained-operation row. This works at
every natural depth and width in the established contiguous layout. The
caller supplies only the original source quantum theorem; no target
semantic theorem, recursive resource proof, or budget witness is required.

`ScopedExecutionAdmission.admitted` is the reusable join. It pins the actual
scoper output, fresh circuit and interpreted command together before
attaching resource facts. `Execution` proves distinct physical record
writes, explicit capacity, and a public/private record partition including
reset-generated records. The access proof starts with no available handles
and retains the conditional-write discipline. Ancilla and public support
bounds apply to reads as well as creations, including software frames.

`LookupCallerResources` lifts the existing recursive segment certificates
through the saved coherent wrapper and root. The root's locally applied
frame consumes no fresh handle. `LookupAdmittedProgram.approximate` and
`exact_source` join these facts to the already accepted source transport.
The approximation allowance remains `L * sourceError`, where
`N = 3*W*2^d + 39*(2^d-1)` and `L = 576^N * 2^(1+3*N)`.

`LookupAdmittedSavedRows.program` joins the actual independently reflected
`LookupExplicitError.qppm` resource row as well. From one source theorem it
returns the actual saved execution's admission, its parsed quantum row with
error `L/8`, and its retained-operation certificate. The operation row still
has zero synthesis error; inherited source approximation is kept separate.

`relative_indices`, `Execution.public_indices` and `Execution.private_indices`
prove distinct zero-origin indices by subtracting explicit placement
offsets, and prove lossless reconstruction of physical addresses. This
does not assert global uniqueness of printable private `m` names before
fresh allocation, or silently remove physical/public placement offsets.

**Still open:** whole-program quantum integration for other Examples and the
three Shor artifacts; corpus-wide printable SSA and capacity declarations;
and remaining unconnected specification columns. No additional file is
counted as fully verified across every column. The whole-program Lookup
quantum/resource/access join is now closed and should be reused rather than
recreating its local or recursive proofs.

Aggregate: `LookupWholeAdmission`. Details: `LookupWholeAdmission.md`.
Evidence: `LookupWholeAdmissionEvidence/`. **4,262 successful build jobs**,
**580 accepted tracked declarations (19 new)**, **21 passing audit tests**,
and **939 matching dependency inputs** (920 Lean modules, 17 stamped readers).
All 938 target inputs are recorded. No missing/rejected exports, mismatches,
unresolved literal paths, or unrecorded target inputs.
Source verification: `2026-09-10T21:58:45Z`.
Validation: `2026-09-10T21:58:49Z`.
No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — explicit recursive approximation transport, 2026-09-10 UTC

Lookup now has an explicit parametric continuity ceiling at every recursion
depth, carried through its coherent wrapper and root. The whole-program
approximate-source endpoint no longer requires a caller-supplied `B` ceiling
or `BudgetInputs`. It combines the original source quantum theorem with the
actual compiler certificate and generates the target error annotation.

```
N = 3*W*2^d + 39*(2^d-1)
slots = 3*N
continuity = 576^N * 2^(1+slots)
target error = continuity * source error
```

Compiler error is zero for this Lookup lowering. Inherited source error is
not assumed zero. The comparison-witness reset remains explicitly bounded;
no operator-norm contraction assumption is introduced.

`ProductionContinuity` and `DraftContinuity` provide reusable rules for runs,
sequence, measured conditionals, parameter branches, loops, normalization,
association, and allocation adaptation. `QromDraftContinuity` applies them to
the existing local drafts; no gate semantics were reproved. The strengthened
recursive assembly is `QromQuantitativeStep`, used by both quantitative and
legacy clients. Existing `QromRecursiveQuantumStep`, `QromAllDepthQuantum`,
and `LookupCallerPackets` signatures are preserved as wrappers, so there is
one recursive quantum assembly implementation.

`LookupExplicitApproximation.from_source` takes the original approximate
source theorem and scalar admission. `family` discharges all compiler
geometry, fuel, physical capacity, and continuity conditions for the existing
contiguous layout, leaving only the source quantum theorem. The actual source
binders and arbitrary amplitudes are retained. Supporting zero parameters
does not assert that the source algorithm's positive-size requirements hold.

`EmitLookupExplicitError.lean` uses the existing checked emitter to produce
`LookupExplicitError.qppm`, a separate artifact with inherited source
allowance `1/8`. Its root postcondition explicitly writes the parametric
bound. `LookupExplicitArtifact` checks its parsed row, definitions, actual
executable and gadget library, proves the saved error is `continuity/8` and
strictly positive, and proves the saved root quantum row from the corresponding
original source approximate theorem. The canonical exact Lookup file remains
unchanged; the emitted example is not counted as fully verified across all
specification columns.

**Still open:** whole-program quantum integration for other Examples and the
three Shor artifacts, corpus-wide printable SSA/access and capacity admission,
and remaining resource/outcome specification columns. Explicit recursive
continuity and whole-program inherited quantum-error transport for Lookup are
now closed. Do not reopen that gap or duplicate the local/recursive quantum
assembly; reuse the bounded packets and the explicit source-spec endpoint.

Aggregate: `ExplicitRecursiveError`. Details: `ExplicitRecursiveError.md`.
Evidence: `ExplicitRecursiveErrorEvidence/`. **4,257 successful build jobs**,
**561 accepted tracked declarations (57 new)**, **21 passing audit tests**,
and **934 matching dependency inputs** (915 Lean modules, 16 stamped readers).
No missing/rejected exports, mismatched inputs, unresolved literal paths,
or unrecorded target dependencies. Source verification: `2026-09-10T21:35:37Z`.
No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — whole-program Lookup quantum compilation, 2026-09-10 UTC

The actual saved `Lookup.qppm` quantum rows now have all-depth source-spec
transport for **the recursive segment gadget, coherent wrapper, and root
program**. `LookupWholeProgram.from_source` uses the original `.prog` root
quantum theorem directly. `LookupOriginalSource` proves the specialization
bridge, so clients do not reprove a specialized algorithm. The actual
source/target libraries, arguments, compilation equality, and frontend
physical record-base translation are checked in `LookupCallerData`.

`LookupCallerPackets` reuses the accepted recursive certificate and the
existing source/target call rules. The root's initial `X` uses
`RetainedFramePacket`: its software frame is applied locally and consumes
no preparation sites or private records. The parsed arbitrary-amplitude
pre/postconditions reuse `QromParsedSpatial` through `LookupCallerSpatial`.
Clean inputs, postcondition locality, and guard exclusion are discharged.

`LookupWholeProgram.family` supplies all compiler lookup, geometry, fuel,
and physical capacity facts for every natural depth and width in the
existing contiguous layout. Only the original source quantum theorem is a
premise. Root fuel bounds are `16*d+66` and `95*d+514`; its resource storage
uses the same `sites`/`slots` formulas as the recursive gadget.

`LookupCallerApproximate.program` retains nonzero inherited source error
via `compiler error + continuity * source error`, with all spatial
obligations discharged. Explicit scalar `BudgetInputs`, especially a
written parametric continuity ceiling, remain obligations.
`LookupProgramResources.saved_row` reuses the existing recursive saved
operation-row certificate with bindings proved for the same environment as
the quantum theorem. The root adds one frame to that operation bound.

**Still open:** whole-program quantum integration for other Examples and
the three Shor artifacts, written parametric continuity ceilings,
corpus-wide printable SSA/access and capacity admission, and remaining
resource/outcome columns. Lookup root/wrapper **quantum** integration is
closed under explicit scalar admission. No additional file is marked fully
verified across all columns. Reuse these caller adapters and the accepted
recursive packets for subsequent callers; do not reopen the local gates.

Aggregate: `LookupCallerQuantum`. Details: `LookupCallerQuantum.md`.
Evidence: `LookupCallerQuantumEvidence/`. **4,244 successful build jobs**,
**504 accepted tracked declarations (34 new)**, **21 passing audit tests**,
and **919 matching dependency inputs** (901 Lean modules, 14 stamped
readers). No missing/rejected exports, source mismatches, unresolved paths,
or unrecorded target inputs. Source verification: `2026-09-10T20:55:27Z`.
No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — all-depth saved Lookup quantum specification, 2026-09-10 UTC

The concrete parsed quantum specification of `unaryQROMSegCoh` in
`Examples/Lookup/Lookup.qppm` now follows from its original QParam source
quantum theorem at **every recursion depth**. The earlier saved-row proof
was depth one. `QromAllDepthSavedSpec.saved_quantum_of_source` now reuses the
all-depth compiler certificate and discharges the actual specification's
clean-input, wire-locality, and guard-invisibility obligations. Its premises
are the source theorem and explicit scalar parameter/placement/capacity
admission. `family` discharges all compiler admission for the existing
contiguous all-depth family, leaving only the source quantum theorem.

The parsed source row's absent error is checked before using the exact
source bridge. `QromAllDepthApproxSpec.compiled` separately handles a proved
reannotation of the same source assertions with nonzero inherited error.
It retains `compiler error + continuity * source error` and discharges the
spatial obligations. Explicit well-formed scalar error/continuity ceilings
remain as `BudgetInputs`; no closed parametric continuity ceiling is claimed.

Reusable support: `BandWireBounds` proves range/strided-band bounds for the
actual specification interpreter. `SpatialGuardedSpec` separates wire
support from budget obligations, preserves support across error emission,
and transports approximate source specs using the existing compiler
capsules. `QromParsedSpatial.parameters_pin` checks the concrete spec context
against the actual source call parameters and the support proof interprets
the original quantified amplitudes.

**Still open:** whole-program Lookup/Examples/Shor caller integration,
written parametric continuity ceilings, corpus-wide printable zero-origin
SSA/access and capacity admission, and remaining resource/outcome columns.
This milestone proves the all-depth saved **segment gadget quantum row**;
it does not mark an additional whole `.qppm` file fully verified. Continue
through the coherent wrapper/root and frontend placement adapters, reusing
the accepted recursive packet and saved-row support proof.

Aggregate: `AllDepthSavedQuantum`. Details: `AllDepthSavedQuantum.md`.
Evidence: `AllDepthSavedQuantumEvidence/`. **4,222 successful build jobs**,
**470 accepted tracked declarations (18 new)**, **21 passing audit tests**,
and **895 matching dependency inputs** (879 Lean modules, 11 stamped
readers). No missing/rejected exports, source mismatches, unresolved paths,
or unrecorded target inputs. Source verification:
`2026-09-10T20:32:18Z`. No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — all-depth Lookup quantum compilation, 2026-09-10 UTC

The all-depth quantum assembly gap for the actual saved `unaryQROMSegCoh`
Lookup gadget is now closed under explicit scalar admission. The source and
target are still independently parsed from `Examples/Lookup/Lookup.prog`
and `Lookup.qppm`. No replacement source algorithm or target quantum
correctness premise was introduced.

`QromAllDepthQuantum.actual`, `constructed`, and `stage` construct the recursive
quantum certificate for every depth. They reuse all four local packets, the
actual target induction, source-call encapsulation, and source write support.
The node proof explicitly threads returned allocator cursors and proves that
the second child and cleanup preserve the first child's retained outcomes.
The leaf includes its complete parametric loop and zero iterations.

`QromQuantumSpecTransport.compiled_spec` connects the result to a proved source
quantum specification using `SpecErrorEmission.block`. It retains the budget
`compiler error + continuity * source error`. The compiler error is zero for
this exact Clifford+T gadget, but inherited source error remains. Its explicit
`GuardErasedSpec.Inputs` obligations cover fresh input, postcondition support,
guard avoidance, and a written continuity/error ceiling; these are not target
semantic correctness assumptions.

`QromQuantumFamily.correct` discharges geometry and physical capacity for a
contiguous layout at every natural depth and width. This includes zero width
and arbitrary table contents. The resource counts are:

- Ancilla sites: `3*W*2^d + 39*(2^d-1)`.
- Private physical records, including resets: `9*W*2^d + 117*(2^d-1)`.

New reusable interfaces are `AllocatedAs.cursor` and `Packet.splice`.
`QromTargetInduction.actual_with_cursors` exposes the actual child offsets;
the old `actual` signature is preserved as a wrapper. Scalar geometry is
explicit in `QromQuantumGeometry.Geometry`, including separation of public
outcomes from data and private allocator storage. The quantum result also
returns the closed final record cursor and the public guard interval.

**Still open:** automatic dispatch through all Examples/Shor callers, their
parsed whole-program source-spec application and written continuity ceilings,
corpus-wide zero-origin private SSA/access and capacity admission, and the
remaining saved resource/outcome rows. No new `.qppm` program is marked fully
verified by this milestone. Physical fresh allocation does not by itself
prove SSA of the printable `m[...]` names.

Continuation should reuse `QromAllDepthQuantum.stage` and the new quantum
contract rather than reopen the local gates or the decreasing recursion.
Sufficient source fuel is `16*d+64`; target scoping fuel is `95*d+512`.
`QromQuantumSpecTransport.compiled_spec` already supplies the source-spec
implication, so the next specification work is its concrete parsed support,
input, budget, and continuity obligations and their caller integration.

Aggregate: `RecursiveQuantumCompilation`. Explanation:
`RecursiveQuantumCompilation.md`. Evidence:
`RecursiveQuantumCompilationEvidence/`.

Validation: **4,216 build jobs**, **452 accepted tracked declarations**
(**36 new**), and **21 passing audit tests**. All **889 inputs** match the
source checkout and isolated snapshot (**873 Lean modules**, **11 stamped
readers**). No missing/rejected declarations, hash mismatches, unresolved
paths, or unrecorded dependencies. Source verification completed at
`2026-09-10T20:13:29Z`. No build remains active in the warm workspace
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.

# Previous compiler milestone — Lookup local quantum blocks, 2026-09-10 UTC

The quantum compilation proofs for all four local components of the saved
`unaryQROMSegCoh` gadget are now discharged: the Toffoli prefix, middle CX,
measured suffix with feedforward, and complete parametric table-selected leaf
loop. Source and target cuts are pinned to the independently parsed
`Examples/Lookup/Lookup.prog` and `.qppm` artifacts.

`QromLocalQuantum.front_packet`, `middle_packet`, and `suffix_packet` construct
actual source/target quantum certificates from scalar wire/resource hypotheses.
`QromLeafQuantum.packet` does the same for arbitrary loop width and table values.
They preserve the existing frame-at-gadget-end convention. All four local
lowering errors are zero; inherited source error and continuity bounds remain
part of the existing source-specification transport.

The fixed blocks reserve respectively 21/3/15 ancillas and 63/9/45 physical
private records. The leaf reserves `3*W` ancillas and `9*W` private records.
These record counts include resets. The suffix writes its one public outcome
and proves that its correction leaves that controlling outcome untouched.
All local interfaces admit arbitrary incoming record bindings and placement.
The loop additionally requires closed caller bases and checks the actual
per-iteration positions `base+3*k` and `recordStart+9*k`.

Reused infrastructure includes the checked run producer, primitive gate
certificates, source interpreter, stateful allocator, branch/loop composition,
and allocator normalization. New `LocalGateMergeForms` proves symbolic H/X/CX/
CCX merger forms. `GuardedProductionDraft.normalize` reuses the existing printed
normalization theorem while retaining guards, allocator bindings, and errors.
A proved terminal-nop association aligns fixed target cuts with local runs.
No target quantum equation is assumed by the new scalar-admission endpoints.

**Remaining:** this is not an all-depth recursive quantum certificate or a
newly fully verified corpus program. Whole Examples/Shor source-spec transport,
corpus-wide private SSA/capacity admission, and remaining saved resource rows
are still unfinished. The next semantic task is to assemble these accepted
local packets around the two recursively produced children.

Useful continuation interfaces:

- `QromTargetInduction.actual` reconstructs the actual saved target at every depth;
  use its local context and two child results rather than redoing target scoping.
- `QromSourceSpine.body_pin` pins the matching source sequence and child arguments.
  Fixed local packet source fuel is `fuel+32`; the leaf-loop packet uses `fuel+33`.
  Both accept arbitrary excess fuel, avoiding an unjustified general fuel-weakening lemma.
- `QromRecursiveComposition.seq_around_call` and `QromSourceSupport` discharge
  retained-guard commutation through recursive source calls. Bridge the closed
  expression parameters to their evaluated `QromSourceSupport.Parameters` values.
- Thread the actual returned cursors through children. Reuse `QromLocalAllocation`,
  `QromAllDepthAllocation`, and allocator layout/count theorems for interval and
  closed-counter facts. Do not identify symbolic private names with physical records.
- `ScopedStructuralCall.guarded_packet` encapsulates the actual source call after
  checking capture, forward calls, and source fuel. The final whole-program endpoint
  should then reuse the existing approximation/source-spec transport.

Validation: `QromQuantumBlocks` passed **4,205 jobs**; all **416 tracked exports**
were accepted (**39 new**), with **21 Python tests** passing. All **878 inputs**
match the checkout and isolated snapshot (**862 Lean modules**, **11 stamped
readers**). No missing/rejected exports, unrecorded dependencies, unresolved
paths, or hash mismatches. Evidence: `QromQuantumBlocksEvidence/`; explanation:
`QromQuantumBlocks.md`. Source verification completed `2026-09-10T19:43:06Z`.

The warm workspace remains
`C:/Users/yezhu/.codex/scratch/FormalRV-compiler-closure-20260910`.
No build is running there after this milestone. Never snapshot over an active
build. The final build log and manifest are preserved in the evidence directory.

# Previous compiler milestone — backward classical and VM admission, 2026-09-10 UTC

The backward compiler producer now reuses the proved ordinary measurement,
printable single-Z measurement, and locally applied Pauli-frame leaves. An exact
identity-resource capsule supplies the stronger earlier-record preservation
property; measurement and frame quantum semantics are not reproved or assumed.

The shared `Generated.correct_with_vm` endpoint joins quantum compilation,
actual interpreter/circuit pins, record uniqueness and bounds, and zero-origin
VM admission for the same target. `Generated.approximate_source_with_vm` combines
that theorem with the assumed-proved input quantum spec. The existing emitter
retains `compiler bound + continuity bound * source error`. Fresh-input,
writer-support, and scalar-budget obligations remain explicit. Exact outcome
probabilities and other specification columns are not inferred from this result.

A parametric descending H/Rz/measurement/feedforward client now has discharged
quantum conditions, SSA, read-before-write, and capacity obligations for arbitrary
loop count and rotation parameter. Both ordinary and printable measurement forms
have source-spec transport. VM capacities are `anc = 3*n`, `m = 6*n`, `c = n`;
the interpreter's separate `9*n` private-record reservation includes reset records.

The regression exposed raw private-name reuse: the intermediate H lowering writes
`m[0],m[1]` repeatedly although the interpreter freshens physical records. The new
untrusted `PrivateRecordEmission` producer materializes explicit zero-origin names.
The compiler certificate checks the resulting actual circuit, and independent
SSA/access proofs check its addresses. This is not a universal renaming theorem
or corpus-wide emitter integration. Negative tests reject raw private-name reuse,
repeated public writes, conditionally unavailable outcomes, and insufficient capacity.

Cached target pins and the existing sealed-certificate pattern keep theorem
application from reconstructing production. The same proof-only optimization was
applied to the earlier descending regression; existing theorem signatures remain.

Validation: **4,191 aggregate jobs**, **377 accepted tracked declarations**
(36 added), **21 Python tests**, and **864 matching recorded inputs**
(848 Lean modules; 11 stamped readers). No missing/rejected exports, unresolved
or unrecorded inputs, or hash mismatches. The final build follows its snapshot.
Evidence: `BackwardClassicalEvidence/BackwardClassical.validation.json`.
Details, reusable APIs, and exact scope: [BackwardClassical.md](BackwardClassical.md).

**Still unfinished:** all-depth Lookup quantum compiler certificates, whole-program
Examples/Shor semantics, corpus-wide private-name/SSA/capacity admission, and
remaining saved resource rows. This milestone adds no fully verified corpus program.

---

# Latest compiler milestone — structural backward production, 2026-09-10 UTC

Automatic compiler certificates now cover descending structural bodies that allocate
private records and incur approximation error. The new guarded backward contract
composes through sequences, measured controls, parameter branches, identity-placement
calls, and all three loop forms. It derives earlier-record preservation from existing
checked local runs and retains the same locally applied frames and quantitative bounds.

The stronger draft extends the ordinary generated draft for the same source and actual
allocated target. Existing source-spec transport is reused unchanged: input semantics
are assumed proved, and both source and compiler approximation remain in the result.
Per-iteration record-floor invariance, allocator interval/pitch equality, and guard
read-only conditions are explicit generated obligations. Exact-run dispatch also checks
backend admissibility before selecting the rule for structurally coherent syntax.

Parametric H/Rz descending loops, a measured-control version, nested loop-H structure,
retained mixed-gadget calls, and closed parameter choices all receive automatic
certificates. Their admission proofs use one qppm_solve_closed invocation each.
The regression proves source-spec transport, zero-trip behavior, the private interval,
and rejection of insufficient capacity or a changed loop bound. The previous empty-record
and coherent-run paths remain available, and the earlier descending regressions rebuilt.

Validation: 4,182 aggregate jobs, 341 tracked accepted exports (49 added this milestone),
21 Python tests, and 855 matching recorded inputs (839 Lean modules; 11 stamped readers).
No missing/rejected exports, unresolved or unrecorded inputs, or hash mismatches.
Evidence: BackwardProductionEvidence/. Details and APIs: BackwardProduction.md.

**Still unfinished:** all-depth Lookup quantum compiler certificates, whole-program
Examples/Shor semantics, and corpus-wide SSA/capacity/saved resource-row admission.
This milestone adds no fully verified corpus program. It closes the structural backward
composition limitation described in the previous milestone below.

---

# Latest compiler milestone — descending production, 2026-09-10 UTC

Automatic guarded/closed production now dispatches `Circ.forRangeDown`. Coherent
bodies reuse the existing checked backward run producer; recursively generated
bodies with an empty private-record interval use the new guarded same-region
composition. Execution and error accumulation both traverse the descending range.
The original compiler, allocator, source interpreter, and frame convention are reused.

The saved `DescendingH.prog` / `DescendingH.qppm` pair now receives its compiler
certificate from the automatic frontend, with resource conditions discharged by one
`qppm_solve_closed` invocation. The shared parser declarations moved to
`DescendingHData.lean` with their old names preserved; the old source/spec proof was
also rebuilt. Compiler clients avoid importing 27 additional source-proof inputs.

New regressions construct descending retained calls with constant and index-dependent
nonzero approximation, transport an assumed-proved source specification through the
existing emitter, and discharge measured-guard conditions around a truncated rotation.
The tests reject a changed target bound/direction and a forbidden control touch.
An order regression derives different bounds (22 versus 21) from unequal amplification.

The shared condition solver now decomposes backward-run Bounds and simplifies literal
Rz read-only checks. The evidence extractor also recognizes Lean identifier suffixes
and refuses to silently omit an unsupported #verify_clean directive.

Validation: 4,169 aggregate jobs, 292 tracked accepted exports (33 added this round),
21 Python tests, and 842 matching recorded inputs (826 Lean modules; 11 stamped readers).
The focused regression passed 4,077 jobs. No missing/rejected exports, unresolved or
unrecorded inputs, or hash mismatches. Evidence: `DescendingProductionEvidence/`.
See `DescendingProduction.md` for scope and the reusable APIs.

**Still unfinished:** all-depth Lookup quantum certificates, whole-program Examples/Shor
semantics, and corpus-wide SSA/capacity/saved resource-row admission. Descending
structural bodies that allocate private records outside the coherent-run fragment
still need recursively composed backward certificates. This milestone does not add a
new fully verified corpus program; it makes compiler proof construction more reusable.

---

# Latest compiler milestone — all-depth access admission, 2026-09-10 UTC

See [AllDepthAccessAdmission.md](AllDepthAccessAdmission.md). Every read in the actual scoped
`Lookup.unaryQROMSegCoh` target now has a prior creation on its execution path, for all
natural recursion depths, closed parameter instances, arbitrary table arrays and every
measurement choice. This includes software frame updates and skipped measured branches.
The proof starts with no available VM handles. A shared actual-target induction and generic
continuation rules replace repeated recursive proof construction.

All-depth public width/address conditions now supply the existing compiler `RecordInputs`
automatically from the explicit bounds `cb + (2^d - 1) <= mBase` and
`mBase + 9*W*2^d + 117*(2^d - 1) <= ctx.M`, with a closed private base. The same target's
ancilla and public classical access bounds follow from creation bounds and definite
assignment. Existing fresh-allocator proofs continue to supply actual circuit record SSA.

`Generated.approximate_source_with_access` combines source-spec transport, actual quantum
execution, fresh record admission and PPM access safety. The Lookup-specific endpoint
derives its record/access inputs at all depths; inherited source approximation and compiler
error are retained. A constructed non-base Lookup instance (`d=1`, `W=1`, arbitrary arrays,
`dim>300`) passes the combined quantum/resource/access theorem with its quantum conditions
discharged. It reuses the syntax cache with explicit arguments and kernel-checked pass
equations. A retained-call regression keeps its symbolic nonzero approximation allowance;
removing a preparation or measurement from the actual saved front block is rejected.

**Validated:** 4,135 integrated jobs, 259 tracked guarded exports (66 additional exports),
and 19 Python tests pass. All 805 target inputs match checkout and private snapshot, with
no rejected/missing exports, unresolved inputs, or hash mismatches. Evidence:
`AllDepthAccessAdmissionEvidence/`. Source `.prog` and saved `.qppm` files are unchanged.

**Whole-program Examples/Shor coverage is still unfinished.** All-depth quantum draft and
condition construction, source data-wire/quantum workspace/cleanliness admission, other saved
gadgets and wrappers, and remaining resource/specification rows still need discharge. Explicit
`forRangeDown` draft generation also lacks a semantic dispatch rule in the current production
frontends. The new all-depth resource/access results do not discharge those quantum obligations.
No additional whole `.qppm` file is counted as fully verified.

# Previous compiler milestone — all-depth resource admission, 2026-09-10 UTC

See [AllDepthResourceAdmission.md](AllDepthResourceAdmission.md). The actual saved
`Lookup.unaryQROMSegCoh` now has constructed fresh allocation, public/private record
SSA, and ancilla preparation SSA at every natural recursion depth and closed parameter
instance, with arbitrary table arrays. The actual production stage and allocated circuit
are connected by checked equations; recursive allocation success is not a premise.

The zero-origin ancilla reservation is `A = 3*W*2^d + 39*(2^d - 1)` and the private
record reservation, including reset records, is `R = 3*A`. Public writes are distinct in
`[cb, cb + (2^d - 1))`. Record capacity follows from the explicit bounds
`cb + (2^d - 1) <= mBase` and `mBase + R <= recordCapacity`, with a closed private base.
Ancilla preparations are distinct and their translated addresses are bounded when
`ancBase + A <= ancillaLimit`. These results reuse generic continuation and allocation
capsules plus local checks on the actual saved blocks. Source/target artifacts are unchanged.

**Validated:** 4,119 integrated jobs, 193 tracked guarded exports (47 additional exports),
and 19 Python tests pass. All 789 target inputs match checkout and private snapshot, with
no missing/rejected exports, unresolved inputs, or hash mismatches. Evidence:
`AllDepthResourceAdmissionEvidence/`.

**Whole-program Examples/Shor coverage is still unfinished.** The all-depth quantum
certificate and compiler draft, read-before-write/classical support, quantum wire and
workspace admission, other saved gadgets/wrappers, and remaining resource rows still
need discharge. These resource proofs add no quantum-error bound; existing source and
compiler approximation transport remains checked. No additional whole `.qppm` program
is counted as fully verified.

# Previous compiler milestone — all-depth target staging, 2026-09-10 UTC

See [AllDepthTargetScoping.md](AllDepthTargetScoping.md). The actual saved
`Lookup.unaryQROMSegCoh` now has a constructed target stage for every natural recursion
depth and every closed parameter instance, with arbitrary table arrays. The existing
scoper succeeds with fuel at least `95*d + 512`. Its actual returned zero-origin ancilla
reservation is `3*W*2^d + 39*(2^d - 1)`.

The proof checks the saved instruction structure, both recursive argument substitutions,
and local counter increments 21, 3 and 15, then composes them using a reusable sequence
continuation theorem. No parent or child scoping success is assumed. The leaf loop keeps
its table-dependent controls and reserves three ancillas per position. The result is
connected to the existing `ClosedProductionCompile.stage` function, including its actual
synthesis and scoping receipts. Source `.prog` and saved `.qppm` artifacts are unchanged.

**Validated:** 4,107 integrated jobs, 146 guarded exports (32 additional exports) and
19 Python tests pass. All 777 target inputs match both checkout and snapshot, with no
missing/rejected exports, unresolved inputs or hash mismatches. Evidence:
`AllDepthTargetScopingEvidence/`.

**Whole-program Examples/Shor coverage is still unfinished.** This closes all-depth
target staging for the saved Lookup gadget, not its all-depth quantum certificate. The
recursive compiler draft, quantum conditions, public-output/ancilla SSA, read-before-write,
physical capacity and remaining resource rows still need discharge. The source and
compiler approximation transport remains checked in the aggregate; staging alone supplies
no quantum-error bound. No additional whole `.qppm` program is counted as fully verified.

# Previous compiler milestone — automatic private-record admission, 2026-09-10 UTC

See [AutomaticRecordAdmission.md](AutomaticRecordAdmission.md). Private-record SSA is now
a theorem of the actual fresh allocator for arbitrary structural nesting and all loop
orders, including preparation-reset records. Successful allocation plus a checked loop
layout gives a duplicate-free private interval. Public writes are retained verbatim.
Public SSA, public/private separation and capacity arithmetic then give uniqueness and
bounds for the actual allocated circuit, without per-program expanded-circuit SSA proofs.

`Generated.correct_with_records` joins that result to the existing compiler's quantum
approximation theorem on the same circuit and interpreted command.
`Generated.approximate_source_with_records` also transports the already-proved source
specification, retaining compiler error and inherited source approximation. The actual
depth-one Lookup target now instantiates the automatic resource path, and the retained-call
regression retains its symbolic nonzero error. All three loop orders are tested at every
trip count. Actual `[11,11]` and `[10,10]` allocation counterexamples demonstrate why loop
capture and public/private overlap must be rejected.

**Validated:** 4,101 integrated jobs, 114 guarded exports and 19 Python tests pass. All
771 actual target inputs match both checkout and snapshot, with no missing/rejected
exports, unresolved inputs or mismatches. Evidence: `AutomaticRecordAdmissionEvidence/`.

**Whole-program Examples/Shor coverage is still unfinished.** The actual all-depth target
scoping/quantum certificate construction, parametric capacity formulas, public-output and
ancilla SSA, read-before-write, and remaining saved resource rows need corpus-wide
discharge. This milestone removes private-record SSA from the per-program proof burden;
it does not establish those separate obligations or add a fully verified whole `.qppm`.

# Previous compiler milestone — all-depth record support, 2026-09-10 UTC

See [RecursiveRecordSupport.md](RecursiveRecordSupport.md). The actual parsed
`Lookup.unaryQROMSegCoh` now has a source write-support certificate for every natural
depth, arbitrary width/table/placement parameters, and any source library resolving to
that gadget. It constructs successful source execution and proves read-only access at
records outside the data region and the declared `cb .. cb + (2^d - 1)` output interval.

The reusable source rules cover all loop orders, measured controls, embeddings, and
forward identity/shifted calls. The all-depth result is connected to the existing quantum
packet sequence rule: child certificates plus checked record intervals yield the parent
error `L2*e1 + e2*K1`, with no assumed parent channel bound. Regression proofs permit
repeated input reads, reject a write to that input, and check that shifted calls leave
classical record destinations unshifted.

**Validated:** 4,093 integrated jobs, 85 guarded exports (30 new), and 19 Python tests pass.
All 763 target inputs match both the current checkout and the private snapshot. There are
no missing/rejected exports, unresolved inputs or hash mismatches. Evidence is under
`RecursiveRecordSupportEvidence/`.

**This does not add a fully verified whole `.qppm` program.** All-depth target quantum
certificates, whole-program Examples/Shor semantic coverage, corpus-wide SSA/capacity
admission, and remaining resource columns are still open. The next recursive step needs
target allocation/width and guard-list certificates; source record preservation is now
available for their quantum composition.

# Previous compiler milestone — 2026-09-10 UTC

See [CompilerClosure.md](CompilerClosure.md). The actual saved depth-one
`Lookup.unaryQROMSegCoh` quantum column now follows directly from the original QParam
source-spec theorem through `Generated.spatial_original_source`. Compiler conditions,
input cleanliness, wire support, and frame-guard avoidance are discharged for the stated
placement, arbitrary positive width, array data, and amplitude family. No target quantum
theorem or manual density-matrix cleanliness premise is assumed.

Three omitted quantum triples in `Lookup.qppm` were restored with the shared checked
emitter. Independent reflection checks source/target rows, definition environments, and
all eight review directives. Executable text and resource rows were preserved exactly.
Restoration alone does not prove the wrapper or whole-program quantum columns.

Guarded and recursive compiler frontends now support `forRangeH` through the existing loop
capsules. Retained-call regressions prove the symbolic, nonzero error `n * error(k)`. The
read-only solver admits low-index controls without imposing an unnecessary prefix bound;
an actual write to the control and a changed loop bound are still rejected. The reusable
exact-source path requires a proof that inherited source error is zero and retains compiler
approximation. Approximate sources retain their error through the general transport.

**Validated:** 4,088 integrated jobs, 55 guarded exports, and 19 Python tests pass. All
758 actual target inputs match the current checkout and all 770 private inputs match the
snapshot. The two concurrently changed paper inputs are supplementary generator-routing
inputs, outside the proof target; the reports retain both mismatches. Three repaired rows
reproduce exactly. Evidence is under `CompilerClosureEvidence/`.

All-depth lookup certificates, whole-program Examples/Shor semantic coverage, corpus-wide
SSA/capacity admission, and remaining specification/resource columns remain unfinished.

# Previous compiler milestone — 2026-09-09

`QromCompiler.md` records the latest result. The actual depth-one QROM compilation now has
all generated quantum conditions proved by the reusable solver, an exact compiler-error
theorem, and source-spec transport through the generic compiler theorem. The target
specification retains inherited approximation error. Actual explicit record uniqueness
and capacity are also proved for this invocation.

The aggregate snapshot build passed 9,250 jobs and all 49 guarded exports for this
milestone. All 2,624 private snapshot inputs match their hashes; 17 Python tests pass.
Concurrent checkout edits, including the shared spec parser and the Gidney source,
mean current-checkout validation correctly fails. `QromCompiler.snapshot-validation.json`
separates the successful snapshot proof from that provenance limitation.

This supersedes earlier statements below that the depth-one QROM quantum conditions
remain unproved. All-depth and whole-program Examples/Shor coverage remain unfinished.

# Closed-recursion production and general quantum assertions, 2026-09-09 UTC

See [ClosedProduction.md](ClosedProduction.md). `ClosedProductionFrontend` now constructs
recursive drafts using the selected-branch scoper and the existing gate/loop/call capsules.
Execution, approximate source-specification transport, and reviewed-row endpoints retain
the actual compiler/interpreter pins and the inherited source approximation error.

`GuardErasedFrame` and `GuardErasedSpec` extend that transport to general ket postconditions,
including superpositions, when their wires omit classical guards. The proof uses projector
locality and the existing frame theorem, without assuming linearity of junk. The existing
comparison reset provides clean witnesses; its norm factor is explicitly included in the
written source-error coefficient. `Generated.reviewed_general_source` proves the reviewed
target quantum column from these structural/scalar checks and the source proof.

For the actual saved `Lookup.unaryQROMSegCoh` at depth one, the complete recursive draft
constructs successfully. Independent proofs establish read-before-write, zero-origin ancilla
SSA, the explicit `cb` classical-output interval, and capacity. Reservations are `6*W+39`
ancillas and `18*W+117` internal records, including reset records, for symbolic width and
array data. Too-small record capacities are rejected. The reusable access and SSA tactics
prove existing semantic predicates rather than replacing them with flags.

**The QROM quantum draft's conditions remain unproved.** Its attempt is preserved as text
and is not imported as a theorem. No additional whole-program Examples/Shor semantic case
is claimed. All-depth recursive quantum certificates, actual internal-record SSA, corpus-wide
capacity, remaining resource rows, and the frontend's remaining call forms are still open.
The checked general-specification theory is broader; corpus instantiation remains necessary.

**Validated:** 9,239 aggregate jobs pass, all 66 new guarded exports are accepted, and all
2,545 snapshot inputs match both the checkout and private build. The actual target closure
contains 1,038 inputs. There are no missing/rejected exports, unresolved paths, or hash
mismatches. Seventeen Python tests pass. Evidence is in `ClosedProduction.validation.json`,
`ReusableCompilation.source-check.json`, and `ClosedProduction.tests.log`.

# Recursive quantum-spec transport and closed-branch scoping, 2026-09-09 UTC

See [ClosedRecursion.md](ClosedRecursion.md). The new `ClosedBranchScoping` interpretation
selects only proved environment-independent parameter guards. This removes the old
all-fuel failure caused by traversing an unreachable recursive arm. Existing primitive
allocation, capture avoidance, loop pitches, call lookup/arity checks, and private scopes
are reused. Selected-branch packet rules retain quantum error, cleanliness, and local
frame guarantees; measured guards and record-dependent expressions are not selected.

The saved [RecursivePhase.qppm](RecursivePhase.qppm) is generated from
[RecursivePhase.prog](RecursivePhase.prog) with calls and parameters intact.
`RecursivePhaseSemantics` proves actual source execution and scoped target execution at
every natural depth, then composes local Rz capsules to bound error by `n*2*pi/2^k`.
The bound is positive for positive depth and below `1/2` when `k=n+4`.

`RecursivePhaseChecked.saved_quantum` proves the saved program's parsed quantum column
from its source-spec proof and `1 < dim`. Numeric bounds, array bindings, clean input and
postcondition locality are discharged. The same-file target formula is
`d*synthEps[k+1] + 2*sourceEps[0]`, with the actual request index `k+1` checked against
the source Rz exponent `k`. Source approximation is retained explicitly.

For this same resolved program, `saved_resources` proves zero-origin SSA, read-before-write
and capacity admission. `RecursivePhaseSavedResources` strictly reads and checks all nine
resource fields, including the nonzero compilation-error expression and embedding fit.
Zero VM handles under the explicit truncation policy do not imply zero approximation error.

Three kernel checks admit the actual saved QROM base cases in both Lookup files and
Cain/Xu, retaining symbolic width, placement, table expressions and loops. Separately,
24 runtime diagnostics accept four saved segments and both Lookup programs at depths 0–3.
These are scope checks, not whole-program quantum correctness claims.

**Validated:** 9,217 aggregate jobs pass, with all 71 new guarded exports accepted.
All 2,497 snapshot inputs match both the checkout and private build; the actual target
closure has 1,015 inputs. There are no missing/rejected exports or unresolved paths.
Seventeen Python tests pass, and regeneration reproduces the saved artifact byte for byte.
See `ClosedRecursion.validation.json` and `RecursivePhase.reproduction.json`.

Still open: quantum capsules for the actual recursive QROM/Shor hierarchies, whole-program
Examples/Shor quantum/classical/outcome coverage, all-depth corpus SSA/capacity admission,
remaining legacy/physical resource rows, and automatic recursive certificate selection in
the production frontend. This checkpoint proves a complete recursive audit-program quantum
transfer; it does not add a whole-program Examples/Shor quantum certificate. The old
`ScopedInterpretation` API remains unchanged; the new interpreter is an explicit adapter.

# Seven reusable QROM operation rows, 2026-09-09 UTC

See [RecursiveQromRows.md](RecursiveQromRows.md). The saved segment, wrapper, and whole-program
operation rows in both Lookup files, plus the Cain/Xu QROM segment row, now have parametric
certificates. `RecursiveQromSavedRows.lean` contains all seven endpoints, each valid for
arbitrary natural `d` and `W` at every specification fuel, including zero.

`BinaryRetainedResources.Capsule` packages actual root/leaf syntax, supported operations,
callee names and arities, decreasing depth, preserved width, and local resource costs.
Its shared induction proves every finite resource execution stays within the closed bound;
a separate theorem constructs a finite resource witness. Each of the three saved recursive
gadgets now instantiates that infrastructure with one `qppm_binary_capsule` proof line.
Lookup wrappers and whole programs compose it without expanding recursion.

The seven saved rows now state explicit `bound: upper` formulas. Segment and wrapper bounds
are `6*W*2^d + 79*(2^d-1)` measurements, `8*W*2^d + 82*(2^d-1)` frames, and `7*(2^d-1)` T states.
The Lookup programs include one extra frame. The supported fragment has zero pending
synthesis error, recorded explicitly; this is not a proof of zero total quantum error or
an erasure of inherited source error.

The generator uses proved capsule data and the existing expression printer. Byte provenance
confirms only those seven resource lines changed, and regeneration is byte-identical.
No instruction, quantum clause, or verification directive was changed. The focused target
passed 4,026 jobs and all seven endpoints; 17 Python tests pass.

**Validated at 15:18:18 UTC:** the aggregate passed 9,205 jobs; all 38 new guarded exports
were accepted. All 1,001 actual target inputs match the checkout and private snapshot,
with no missing/rejected exports, unresolved paths, or private/target mismatches.
`RecursiveQromRows.validation.json` records the complete evidence. The broader 2,468-input
inventory records two concurrent main-only edits outside the target:
`FormalRV/Audit/GidneyEkera2021/Semantic/Arithmetic/PhaseProducts/MaskedPhaseFlips.lean` and `FormalRV/Audit/Semantic/Shared/Composition/Hoare.lean`.
They are retained in the report and do not affect target validation.

Still open: whole-program Examples/Shor quantum assertions, recursive approximation
transport, full read-before-write/SSA/capacity admission, other saved rows and physical
resource fields, and automatic compiler selection of these binary resource certificates.
This milestone adds two whole-program operation-resource certificates, not two fully proved
quantum specifications. The prior fixed-fuel GE2021 checkpoint remains below for history.

# Fixed-fuel QROM resource summary, 2026-09-09 UTC

See [QromSummary.md](QromSummary.md). The fixed-fuel operation-row gap is closed for the live
GE2021 `unaryQROMSegCoh` gadget. Its three count definitions now contain the proved closed
forms; their actual saved applications are correct at every fuel at least one, including
the existing default of 64, for arbitrary natural depth `d` and width `W`.

`EkeraResourceSummary.saved_operations_correct` reuses the retained-call execution bound
and finite resource-execution witness, using the cost evaluated from the actual live row
at fuel 64. `call_stable` exposes the summary to other gadgets with explicit arity, actual
argument translation, and actual argument bindings. Callers need no recursion expansion.

The generic `BinaryResourceSummary` rules prove the binary-tree formula once. Their scalar
expression theorem supports nonzero approximation budgets; this exact QROM fragment still
has zero pending synthesis error. Recursive approximate-quantum error composition is not
claimed by this operation-resource result.

The previous guarded-equation `.qppm` is retained as `GE2021GuardedResources.qppm`, and the
earlier reader now selects that explicit intermediate. Earlier theorem statements have not
been weakened. New Lean pins prove that the optimized live file has the same full gadget
table, program, parameters, written/parsed specification clauses, verification checks,
outcome-error field, resource row, and all function definitions except the three summarized
operation functions. The intermediate remains linked to the live target by those proofs.

The summary generator reuses the proved data and existing expression printer. The byte
postpass changes only three definitions, preserves provenance, and refuses unrelated live
file changes. This is currently a certified GE2021 postpass; the general example emitter
still produces guarded equations. Automatic summary discovery for other gadgets is open.

**Validated at 14:03:20 UTC:** all 9,199 aggregate jobs passed. All 19 guarded exports across
three new modules were accepted with standard axioms only. All 993 actual target inputs
match the checkout and private build, with no missing/rejected exports, unrecorded target
inputs, unresolved literal paths, or private/target mismatches. The focused build passed
4,024 jobs, thirteen Python tests passed, and coherent regeneration reproduced the applied
equations exactly. See `QromSummary.validation.json` and `QromSummary.tests.log`.

The broader 2,425-input freshness check records two concurrent changes outside the target:
`FormalRV.lean` and `FormalRV/Compile/SymbolicRecordLookup.lean`. They remain visible in
`QromSummary.freshness.log`; the target validator passes without any rule relaxation.
The preceding checkpoint is preserved under `ReusableCompilation.before-qrom-summary.*`
and `RecursiveQrom.before-summary.validation.json`.

**Full Examples/Shor semantic/specification coverage remains unfinished.** Remaining work
includes recursive quantum/SSA composition, full capacity/access admission, all physical
resource fields, other saved rows, automatic summary discovery, and actual-file clients for
Cain/Xu and Lookup. The corrected GE2021 operation row has no remaining depth-dependent
specification-fuel restriction.

# Recursive QROM operation resources, 2026-09-09 UTC

See [RecursiveQrom.md](RecursiveQrom.md). A concrete emitter bug dropped the base-case guard
from recursive resource equations. The emitter now preserves parameter guards that enclose
calls into recursive cycles; other reservations retain their previous conservative behavior.
Exactly three GE2021 saved QROM operation definitions were repaired from the actual parsed
body, with byte-level provenance. The program instructions and source semantic clauses were
not regenerated.

New reusable retained-call resource rules handle actual first-match lookup, argument binding,
sequences, branches, and loops. The actual GE2021 `unaryQROMSegCoh` client proves, for arbitrary
natural depth `d` and width `W`, measurement/frame/T upper bounds of
`6*W*2^d + 79*(2^d-1)`, `8*W*2^d + 82*(2^d-1)`, and `7*(2^d-1)`. It also proves a finite
resource-projection execution exists and connects the bounds to the actual saved row.

The row proof requires evaluator fuel at least `d+1`; arbitrary depth at the fixed default
fuel of 64 remains open. This QROM fragment has zero pending synthesis error. The general
guard translation also preserves arbitrary expression values, including nonzero error
budgets; the QROM result is not a recursive approximate-quantum correctness theorem.

**Validated at 13:40:44 UTC:** all 9,196 aggregate jobs passed. All 33 guarded exports across
five new modules were accepted with standard axioms only. All 989 actual target inputs and
all 2,420 inventoried inputs match both the checkout and private build, with no missing or
rejected exports, unrecorded inputs, unresolved paths, or mismatches. The emitter compile
check and nine Python tests also passed. The first aggregate attempt's final-module exit
is preserved in `RecursiveQrom.aggregate-failed.log`; the retry passed without proof changes
or validator relaxation. See `RecursiveQrom.validation.json` and `RecursiveQrom.tests.log`.

**Full Examples/Shor semantic/specification coverage remains unfinished.** The proved
operation-resource projection does not establish recursive quantum execution, SSA/access,
capacity admission, or all nine physical resource fields. Cain/Xu and Lookup still require
actual-file recursive resource clients; their saved rows were not repaired by this change.
Next: proved closed-form summaries for fixed-fuel specification use, reusable actual-file
clients, and recursive quantum/SSA composition. Reads following conditionally skipped writes
remain rejected. The preceding checkpoint is preserved under
`ReusableCompilation.before-recursive-qrom.*`.

# Nested resource functions and guarded parameter branches, 2026-09-09 UTC

See [RecursiveResourceBranches.md](RecursiveResourceBranches.md). The resource-function
bridge now composes proved bodies with further retained calls and states correctness at
every sufficient evaluator fuel. Actual Gidney/Ekera `accYSwapG` and `relocAdder` clients
prove two and three nested function levels against the actual scoper output, including
natural loop bounds and parameter bindings. This is an acyclic hierarchy, not yet the
self-recursive QROM hierarchy.

The two gadgets' actual nine-field saved rows are checked under explicit physical-layout
bindings. Their ancilla/record widths are respectively `9*bits`/`27*bits` and
`100*n`/`300*n`. Four actual complete Pauli programs also have saved legacy-row proofs;
exact rows use every execution, and the conditional row uses the reservation upper bound.
These are six new saved-row clients, not six new whole quantum-specification proofs.

Guarded parameter branches now have capsule, packet, draft, and automatic frontend rules.
The parameter selects the classical guard set and approximation bounds, while the allocator
reserves both branches. A generated regression proves both parameter choices with different
retained controls and different positive truncation errors. The shared condition solver
now handles the associated Rz reservation equations without per-client unfolding rules.

The actual whole-program scoping diagnostic accepts vanilla Shor and Gidney 2025 at fuel
512; both were refused at 64/128. Lookup, Gidney/Ekera, and Cain/Xu remain refused in recursive
QROM expansion at all three tested limits. A separate Lean counterexample proves that the
current scoper can refuse every finite fuel even when a parameter selects a terminating
`nop` arm, because it expands the unreachable recursive arm too. This all-fuel theorem is
about the isolated regression, not the three saved programs.

Two direct whole-program kernel-witness attempts exceeded the 8 GB memory limit. The attempt
is retained as `WholeProgramScoping.attempt.txt`, outside the aggregate, explicitly marked
unvalidated. The two successful runtime scoping results are not counted as kernel proofs.
Future work should reuse intermediate gadget scoping certificates rather than reduce the
entire expanded tree in a single proof.

**Validated at 06:33:55 UTC:** all 9,191 aggregate jobs passed. All 66 guarded exports across
12 modules were accepted with standard axioms only (60 new declarations and six existing
frontend exports), and all 984 actual target inputs matched the checkout and private build.
There were no missing/rejected exports, unrecorded target inputs, unresolved paths, or
private/target mismatches. The focused build also passed all 4,046 jobs; all six Python
snapshot/namespace tests passed.

The broader 2,398-input freshness inventory records five concurrent checkout changes outside
the target: `FormalRV.lean`, `Audit/Hoare.lean`, and the Cain/Xu files
`HoareModExpDischarge.lean`, `HoareSemanticChain.lean`, and `HoareSemanticDischarge.lean`.
The target validator passes; the broader freshness command reports these mismatches.
See `RecursiveResourceBranches.validation.json` and `RecursiveResourceBranches.freshness.log`.
The previous 9,181-job checkpoint is preserved as
`ReusableCompilation.before-recursive-resource-branches.*`.

**Whole-program Examples/Shor semantic/specification coverage is still unfinished.**
Recursive QROM execution/resource composition, remaining producer/prepass and synthesis
cases, all remaining saved rows, and whole-corpus capacity/access/classical/outcome/error
assembly remain. Source-specification reuse and approximation transport were not weakened,
and the earlier restriction on reads after conditionally skipped writes remains intact.

# Retained resource functions and saved legacy rows, 2026-09-09 UTC

See [RetainedResourceRows.md](RetainedResourceRows.md). The new function encapsulation theorem
reuses the resource proof of an actual resolved body, checks first-match definition lookup,
formal/actual argument binding and arity, and accounts for one unit of evaluator fuel. The
actual Gidney/Ekera `cPrepConst` functions instantiate it; all nine of that gadget's saved
numerical resource fields are checked under explicit layout bindings.

A strict legacy reader accepts exactly the four operation fields plus an optional bound.
It preserves omitted/upper/exact modes, rejects malformed fields, and proves upper bounds
against the actual reserved counter. Exact mode requires agreement with every execution;
a skipped frame in the actual saved PauliCall program refutes relabelling its reservation as
exact. Actual constant-preparation rows from Cain/Xu, Gidney 2025, and vanilla Shor now have
operation proofs, with body pins to the existing semantic clients. Gidney's gadget has no
quantum clauses and is explicitly treated as a resource-only selection.

The actual full PauliCall program now uses the generic producer and its original `.prog`
specification proof in one endpoint containing the full assertion, outcomes, saved operation
row, zero compiler error, and access/SSA admission for the same target. Its extra parity
capacity premise is explicit. This replaces neither its prior hand-assembled proof nor the
source semantic proof assumed by the user. It is a reusable-route demonstration, not another
newly proved algorithm. Approximate source/error transport remains unchanged.

**Validated at 04:55:02 UTC:** all 9,181 aggregate jobs passed and all 52 new exports were
accepted with standard axioms only. All 970 actual target inputs matched both the checkout and private snapshot, with
no missing/rejected exports, unrecorded inputs, unresolved paths, or private/target mismatches.
The broader 2,358-input inventory records three concurrent checkout changes outside the
target closure: `FormalRV.lean`, `Audit/Hoare.lean`, and `Compile/PhysicalActionRequirements.lean`.
They remain in the freshness and validation reports. The target validator passes; the broader
freshness command reports those mismatches. See `RetainedResourceRows.validation.json` and
`RetainedResourceRows.freshness.log`. The preceding checkpoint is preserved as
`ReusableCompilation.before-retained-resource-rows.*`.

**Full Examples/Shor coverage remains unfinished.** In particular, the new single-call bridge
does not yet prove a recursive retained-call function hierarchy against the semantic scoper.
Whole-program semantic producer/prepass/synthesis paths, all saved-row instantiations,
physical capacity fields missing from legacy rows, and full-corpus assembly of approximation,
outcome, classical-support and access certificates still remain. No original artifact was
rewritten, no target semantic premise was introduced, and no prior theorem was weakened.

# Definite assignment, capacity, and full assertion transport, 2026-09-09 UTC

See [AccessFullSpec.md](AccessFullSpec.md). The new access analysis proves that every actual
handle read follows a creation on the same execution path. It handles parametric branches,
ascending/descending loops and skipped measured bodies, keeping the three VM namespaces
separate. Executed creations are proved to be a sublist of the existing reserved SSA writes;
explicit capacity admission therefore bounds every read and creation and preserves uniqueness.
Implicit record-dependent indices/branches are rejected instead of defaulting to zero.

The actual saved Cain/Xu readout and its actual scoped semantic stage have parametric
assignment proofs. Its established two-trip semantic instance also has placed namespace
admission. The generated physical column proves the real 31-wire layout fits; three trips
at that capacity are rejected. Regressions also reject skipped writes used later, namespace
confusion, reversed execution dependencies, insufficient namespace capacity, and implicit
record reads. Repeated reads are correctly permitted by SSA.

The new full-assertion transport reuses the actual guarded producer and reviewed target row
to carry the quantum and classical parts of `ensures` through one comparison state, retaining
compiler error plus continuity times source error. It resolves the mismatch between one-sided
classical support and projector-sandwich locality by recording both supports; the existing
Hermiticity theorem supplies the second support for exact source proofs. A nonempty-classical
regression retains `1/64 + 2*(1/32) = 5/64`. Classical bands may overlap retained guards.
No existing theorem contract or capsule structure was weakened, and no original artifact was
rewritten. Outcome probabilities remain a separate existing column to assemble at a full-file
endpoint; “full assertion” does not mean the whole file is certified.

**Validated at 03:29:46 UTC:** all 9,173 aggregate jobs passed and all 55 new exports were
accepted with standard axioms only. All 960 actual target inputs matched the checkout and
private snapshot. There were no missing/rejected exports, unresolved paths, unrecorded inputs,
or private/target hash mismatches. The broader 2,327-input manifest records one checkout change
outside the dependency closure, `Examples/CompilerExport/GuardedLoopScope.lean`; it remains in
both freshness and validation reports. See `AccessFullSpec.validation.json` and
`AccessFullSpec.freshness.log`. The preceding checkpoint is preserved under
`ReusableCompilation.before-access-full-spec.*`.

**Full Examples/Shor coverage remains unfinished.** Missing semantic producer/prepass/synthesis
paths and actual whole-program source-spec instantiations remain, as do retained-call resource
definition/fuel correspondence, strict legacy resource-row verification/migration, and
whole-corpus instantiation of the new access, assertion, and capacity interfaces. Dynamic
record-dependent indexing requires a separate supplier/access proof. These are not hidden by
the new certificates. The preceding validated checkpoints follow.

# Resource proofs reuse source-specification contexts, 2026-09-09 UTC

See [LocalResourceContext.md](LocalResourceContext.md). The global context restriction is
closed: generated resource proofs now reuse the existing semantic `ContextFor` certificate
and syntactic input-scope checks. Unrelated dimension entries and nonintegral error arrays
remain available to the same specification. The generic proof handles array reads, nested
shadowing, and every supported resource loop/branch constructor. Existing public theorem
statements are preserved.

The actual Cain/Xu readout client proves its generated count expressions and all generated
numerical column fields from that context. Its column and SSA write checks inspect the real
saved scoper output, tied to the existing semantic stage. Compiler-budget preservation and
reviewed total-error equations require no index-context premise. A positive error-array
regression retains `1/64 + 2*(1/32) = 5/64`; its compiler budget uses the existing zero-error
compilation theorem. The separate nested array/descending-loop regression proves count
`j+1` under repeated binder shadowing. Negative tests reject wrong parameter values,
undeclared loop-bound names, and fractional error values used as indices.

**Validated at 02:17:45 UTC:** the coherent aggregate passed all 9,165 jobs and all 47 tracked
exports were accepted with standard axioms only. All 2,306 snapshot inputs matched both the
checkout and private workspace, including all 952 actual target dependencies. There were no
missing/rejected exports, unresolved paths, unrecorded inputs, or hash mismatches. See
`LocalResourceContext.validation.json` and `LocalResourceContext.freshness.log`. The prior
resource checkpoint is preserved under `ReusableCompilation.before-local-resource-context.*`.

**Full Examples/Shor coverage remains unfinished.** Missing semantic producer/prepass/synthesis
paths, whole-program source-spec instantiations, read-before-write/classical-support proofs,
resource-function definition/fuel correspondence, capacity admission, and legacy saved-row
migration/verification remain. No original `.prog` or `.qppm` was rewritten in this checkpoint.

# Generated resource columns and SSA writes, 2026-09-09 UTC

See [ResourceSSA.md](ResourceSSA.md). The existing resource-expression generator now has a
structural proof against the actual reserved counter, including every supported loop/branch
constructor. Index translation preserves natural subtraction, zero-divisor behavior, arrays,
conditionals and loop shadowing. The shared column generator proves all numerical fields and
binds synthesis error to the explicit compiler budget. Its saved-stage adapter uses the same
synthesis/scoping output and ancilla width as the semantic compilation producer. The reviewed
target error retains compiler error plus continuity times inherited source error.

The new SSA theorem derives global write uniqueness and namespace bounds from generated local
address equations on the real PPM instructions. It covers separate ancilla, internal-outcome
and source-record namespaces, including ascending/descending loops and reserved branches.
It does not assume a `Nodup` conclusion or accept a replacement resource trace from the client.

The actual Cain/Xu `cxExpMeasure` gadget now has proofs of its saved four-field resource row
and symbolic written-handle uniqueness. For `N=numMults*wExp`, it reserves `7*N` measurements,
`9*N` frames, `3*N` ancillas, `6*N` printed internal outcomes and `N` source records. The
channel's `9*N` private records additionally include preparation resets. The existing positive
two-iteration semantic witness also satisfies the namespace checks. Regression proofs reject
reused handles, reserved-branch aliases, unresolved synthesis and calls, and erasing inherited
approximation (`1/64 + 2*(1/32) = 5/64`).

**Validated at 01:19:03 UTC:** 9,162 aggregate jobs, all 33 new exports accepted with standard
axioms only, all 949 target inputs matched the checkout and private snapshot, and no missing,
rejected or unresolved target exports/inputs. The 2,287-input broader manifest has three
checkout changes outside the target dependency closure: `FormalRV.lean`, `Audit/Hoare.lean`,
and `Audit/GidneyEkera2021/HoareContractChainMeasured.lean`. All remain in the evidence.
See `ResourceSSA.validation.json`, `ResourceSSA.freshness.log`, and the canonical build/source
reports. The preceding checkpoint is preserved under `before-resource-ssa` filenames.

**Full Examples/Shor and complete specification coverage remain unfinished.** Remaining work
includes the missing semantic producer/prepass/synthesis paths, whole-program source-spec
instantiation, read-before-write and classical-support proofs, local specification-context
agreement for extra real-valued error inputs, resource-function definition/fuel correspondence,
capacity admission, and migration/verification of legacy resource rows. No original `.prog` or
`.qppm` was rewritten in this step. The previously validated checkpoint follows.

# Automatic guarded compilation producer, 2026-09-09 UTC

See [GuardedProducer.md](GuardedProducer.md). The new guarded producer automatically composes
resource-allocating classical controls, sequences, symbolic ascending loops, and
identity-placement gadget calls. It reuses the ordinary producer and existing guarded
capsules. Actual allocator output, cursors, record maps, source-control read-only conditions,
and local applied frames remain checked; clients do not supply packet trees or target-channel
equations.

The real Cain/Xu `cxExpMeasure` gadget is proved parametrically from its saved `.prog` to its
saved `.qppm`, including measurement, conditional CX, and the applied X frame. The client uses
`qppm_solve_guarded [parameters, context]` to discharge 42 generated checks from four address
inequalities. Its zero compiler error, record interval, retained records, actual saved-channel
correctness, and two-iteration witness all passed. Positive regressions include a
resource-allocating conditional CX and a nonzero truncation bound below 1/16 at precision 7.
Negative regressions reject control overwrites, suffix overwrites, and a changed target control.

The `Generated.reviewed_prog_source` theorem in `GuardedProductionReviewed.lean` belongs to
the `GuardedProductionFrontend` namespace. It transports the original source quantum
and outcome proofs to the reviewed target row. Quantum error includes compiler error plus
continuity times the full inherited source error; probability error adds compiler and source
tolerances once. Source postcondition equality prevents silently dropping inherited error.
Classical controls and the existing writer-support conditions remain explicit inputs.

**Validated at 00:16:04 UTC:** 9,154 aggregate jobs, all 54 milestone exports accepted with
standard axioms only, and all 941 actual target inputs matched the checkout and private
snapshot. The entire broader 2,268-input manifest also matched, with no unresolved paths,
missing exports, or rejected exports. See `GuardedProducer.validation.json` and
`ReusableCompilation.source-check.json`.

The first aggregate passed its proofs, but `GE2021.shared.prog` changed during the build.
The validator rejected that stale input; the snapshot and affected readers were refreshed
and rebuilt before final validation. Initial evidence remains under
`ReusableCompilation.guarded-producer-source-drift.*` and `GuardedProducer.source-drift.*`.
The previous checkpoint is preserved under `before-guarded-producer` filenames.

This proves the selected Cain/Xu gadget's compilation, not the whole Shor algorithm or all
saved specification columns. Remaining work includes guarded parameter-branch and
descending/embedding dispatch, reverse/control prepass provenance, synthesis in merged runs,
useful symbolic error ceilings, full saved-row instantiation, and classical/resource/SSA
specification columns. The previous validated checkpoint follows.

# Retained-frame and outcome continuation, 2026-09-08 UTC

See [RetainedFrames.md](RetainedFrames.md). The ordinary saved-program producer now handles
resource-free retained X/Z frame conditions, composing with printed measurement/reset. The
actual Primer `mz`, Shor `measurePhase`, Gidney `mzDescending`, and Gidney `ventCorrectAt`
gadget compilation proofs have passed with symbolic loop bounds and inhabited instances.

`ScopedOutcomeTransport` derives probability transparency and error from capsule frame
closure and read-wire bounds. `ProductionSavedOutcomes` combines proved source quantum and
outcome columns for the same actual saved channel. Compiler quantum error plus continuity
times inherited source quantum error, and compiler probability error plus inherited source
probability error, remain explicit. **Validated at 18:50:01 UTC:** 9,141 aggregate jobs,
all 63 milestone exports accepted with standard axioms only, and all 928 actual target inputs
matched the checkout and private snapshot. The 2,196-input broader manifest has one changed
checkout file outside the target dependency closure, `Audit/Hoare.lean`; it remains recorded,
and no target mismatch was waived. See `RetainedFrames.validation.json` and
`ReusableCompilation.source-check.json`.
`ProductionReviewedOutcomes` also connects the original `.prog` semantic proofs to the
reparsed target row. Its source postcondition equality retains inherited quantum error,
which the existing `SameClauses` relation alone intentionally does not pin. Negative tests
cover erased source quantum/probability tolerances.

This does not claim full Examples/Shor or all saved-spec-column coverage. Resource-allocating
retained controls, other remaining dispatch/prepass gaps, classical-support/resource/SSA
columns, and full saved-row integration remain open. The previous validated checkpoint follows.

# Printed-measurement continuation, 2026-09-08 UTC

See [PrintedMeasurement.md](PrintedMeasurement.md). The automatic producer now lowers source
measurement to the actual saved single-Z measurement through a shared clean-syndrome packet.
The old Primer channel theorem delegates to that shared proof. Address separation, syndrome
placement, allocation, local frames and approximation bounds remain explicit obligations.

`ProductionSavedFrontend` uses the same draft builder against the actual saved program and
library. Its exact/approximate source-spec endpoints reuse the source proof and preserve
compiler error plus explicit continuity times inherited source error. No whole-target channel
equality or manually assembled admission is supplied by the caller.

The actual Gidney `gQftStage` call and its symbolic repeated-call loop pass generated proofs,
including a two-call witness and the empty loop. A rotation/printed-measurement regression
retains the conservative nonzero bound `4*pi/2^k`; changed axes, changed records and aliasing
are rejected. The sequence splitter now retains target subtrees, avoiding repeated list
reconstruction during reduction. The focused loop module passed in 414 seconds; further
proof-checking cost reduction remains useful.

**Verified 17:45:59 UTC:** 9,133 aggregate jobs; all 59 milestone exports accepted with standard
axioms only; all 920 actual target inputs matched the checkout and private snapshot. The
2,188-input broader manifest has two checkout changes outside the target dependency closure:
`Audit/Gidney2025/HoarePowerProductRelease.lean` and
`Examples/CompilerExport/RotationCertificate.lean`. Both remain in the report; the broader
snapshot is not claimed fully unchanged. Evidence is in `PrintedMeasurement.validation.json`
and `ReusableCompilation.source-check.json`.

The first aggregate also passed, but `Gidney2025.prog` changed during that build (comments
and another gadget's spec; the checked gadget body was unchanged). That target-input mismatch
was not waived: the snapshot was refreshed and affected readers rebuilt before final validation.
The initial build and mismatch reports remain under
`ReusableCompilation.printed-measurement-source-drift.*` and
`PrintedMeasurement.source-drift.validation.json`.
The previous passing milestone is preserved under
`ReusableCompilation.before-printed-measurement.*` and
`RunGrouping.before-printed-measurement.validation.json`.

This proves the real gadget's compilation; its saved row has no quantum contract. The generic
spec endpoints cover the quantum approximation assertion column, not every saved outcome,
resource or verification-directive column. Full Examples/Shor coverage remains unfinished:
retained classical control/reset, descending/embedding dispatch, prepass provenance, synthesis
inside merged runs, symbolic error ceilings and complete saved-spec-column proofs remain.

# Source/target association continuation, 2026-09-08 UTC

See [RunGrouping.md](RunGrouping.md). The automatic producer now groups adjacent coherent
operations across mixed sequences and checks source fuel stability. A structural theorem
preserves every non-sequence node, including loop binders, parameters and gadget calls.
Target association is proved through the actual allocator, preserving resource cursors,
record maps, local applied frames and all approximation/amplification bounds.

`ProductionAssociatedArtifact` runs the saved synthesis/scoping passes and derives channel
equality from a checked syntax relation. Its generic exact/approximate source-spec endpoints
reuse the source proof and preserve compiler error plus explicit continuity times source error.
The shared producer no longer needs identical target parentheses or redundant no-ops.

New regressions exercise exact runs around measurements, a parametric nonzero error sum,
different saved allocated syntax, and rejection of changed records, changed loop bodies,
insufficient source fuel and failed saved scoping. Parsed `powerProduct` bodies in all three
Shor audits share the checked source-regrouping step; their full saved specs remain open.
The existing generated `nparH` saved quantum row passes again without increasing its timeout.

**Verified 06:10:06 UTC:** 9,125 aggregate jobs; all 92 milestone exports accepted; all
912 actual target inputs matched the checkout and private snapshot. The 1,965-input broader
manifest has one checkout mismatch outside the target dependency closure:
`Audit/CainXu2026/HoarePreparationModExp.lean`, changed during the build. This does not affect
the checked target, but the broader snapshot is not claimed fully unchanged. Evidence is in
`RunGrouping.validation.json` and `ReusableCompilation.source-check.json`.

Previous verified evidence remains under `ReusableCompilation.before-run-grouping.*` and
`CorpusDispatch.before-run-grouping.validation.json`. Full Examples/Shor coverage is still
unfinished: printed measurement transport, retained-classical invariant propagation,
descending/embedding dispatch, prepass provenance, synthesis inside merged runs and complete
saved spec columns require additional work. The older coverage census has not been relabeled
as semantic proof coverage.

# Corpus-dispatch continuation, 2026-09-08 UTC

**Verified 03:59:23 UTC:** 9,114 aggregate jobs; 47 milestone exports accepted; all
901 target inputs and all 1,920 manifest inputs matched, with no discrepancies.

See [CorpusDispatch.md](CorpusDispatch.md). Generated admissions now include ordinary
measurement, parameter branches and `forRangeH`. The same producer and actual saved-file
allocator checks certify constant-preparation gadget bodies in all three Shor audits and
normal Examples/Shor, with parametric zero compiler error. A generated branch/loop regression
also retains a nonzero truncation bound. Full Shor program/spec-column coverage remains open;
the census explicitly reports the remaining source forms and unmapped artifacts.

The shared `ProductionArtifact` endpoints combine source proofs with the generated compilation
certificate and a saved-file syntax check, preserving inherited approximation error.
Validation and exact scope are recorded in `CorpusDispatch.validation.json` and
`ProductionCoverage.json`; the previous checkpoint is preserved under `before-corpus-dispatch`.

# QParam → QParamPPM source-specification transfer checkpoint

## Generated-obligation continuation, 2026-09-08 UTC

[GeneratedObligations.md](GeneratedObligations.md) describes `ProductionFrontend.build`.
It constructs the structural admission, bounds and conditions from the source and actual
compiler/scoper outputs. Clients prove generated syntax/scalar conditions and reuse their
source specification; they no longer construct `Checked` trees for this fragment.

The enclosing target guides call and loop bodies, including the saved renderer's statement
association. Whole coherent runs are selected before sequence dispatch. Exact summaries
carry a reusable zero-error proof; approximate summaries retain their parametric error.
The exact/approximate source endpoints reuse the existing specification emitter and preserve
inherited source error with an explicit continuity ceiling.

The regressions cover the saved Primer `nparH` quantum row, nested calls with the bound
`sum i<n, 2*pi/2^(j+i)`, missing arguments, zero-trip missing-call rejection, and two inverse
S gates merged into one Pauli frame. No saved `.prog` or `.qppm` has been rewritten.

**Validation:** all **41 new exports** passed the standard-axiom guards, and the aggregate
passed **9,108 jobs** with remote caches disabled and full rehashing. At **02:59:20 UTC**,
all **892 actual target inputs** matched the checkout and private snapshot. The manifest
records **1,901 inputs**; all private inputs matched. Two historical checkout extras changed:
`Audit/CainXu2026/Semantic/SmallRows.lean` and `Compile/LogicalProjectorExistence.lean`.
Neither is a target dependency. The complete mismatch list remains in
[GeneratedObligations.validation.json](GeneratedObligations.validation.json), whose milestone
result is successful; the broad all-input source check retains its two-extra failure.

Two earlier successful builds caught concurrent changes to Cain–Xu and Gidney source files.
They were followed by refreshed snapshots and builds, not accepted as current-source evidence.
Their reports are preserved as `GeneratedObligations.initial.validation.json` and
`GeneratedObligations.refresh1.validation.json`, with corresponding `ReusableCompilation`
snapshots and logs. The previous 9,099-job evidence remains in
`ReusableCompilation.before-frontend.*`.

**Remaining:** arbitrary open-run accumulation across mixed structural boundaries, other
loop forms, retained controls, reverse/nonidentity calls and general synthesis dispatch.
Automatic symbolic `SExpr` ceiling generation and whole-Examples/Shor certification remain.
These new proofs cover quantum rows, not every independent outcome/resource/printed-SSA row.

## Structural producer continuation, 2026-09-07 UTC

[StructuralProducer.md](StructuralProducer.md) documents the new shared syntax-indexed
producer. `ScopedPacketProducer.produce` constructs every quantum child certificate for
exact runs, approximate Rz leaves, sequence, ascending loops and nested forward identity
calls. Normalization and actual allocator equivalence connect printed private names without
discarding their destination/read bindings. Zero-trip loops still require a successful
symbolic body allocation check.

`ScopedProducedSpec` now supplies one exact-source and one approximate-source endpoint for
every admitted tree. The endpoints use the actual compiler, policy and scoper equations,
reuse the existing source proof and emit the existing QParamSpecPPM block. Source approximation
is retained as compiler error plus an explicit continuity ceiling times source error.

`StructuralNparH` proves the actual saved Primer gadget quantum row with the existing source
superposition theorem. `StructuralNparHCorpus.DJ.parsed_spec` reuses precisely the same producer
and source theorem for the saved DJ row; it adds only file/scoper checks. The same generated
source row also holds for the normal and ShorLegacy libraries under explicit placement bounds.
These are not counted as proofs of their differing or missing saved contracts. The audit
checks LP2's repeated private destinations, ShorLegacy's exact contract-free spec text and the
normal Shor row's missing bound for the concrete placement used here.

`NestedRzProduction` produces a loop around two nested calls with exponent `j+i`, deriving
the nonzero bound `sum i<n, 2*pi/2^(j+i)`. It also checks missing-argument rejection and a
positive allowance below one. No child packet or target quantum lemma is a client input.

All **43 new exports** passed the Lean standard-axiom guards. The aggregate build passed
**9,099 jobs** with remote caches disabled and full rehashing. At **21:19:12 UTC**, all
**1,813 manifest inputs**, including **883 actual target dependencies**, matched both the
checkout and private snapshot. There were no missing/rejected exports, unresolved inputs or
hash mismatches. [StructuralProducer.validation.json](StructuralProducer.validation.json)
records the result; reproduce it with `validate_checked_calls.py --milestone structural-producer`.
The preceding 9,091-job checkpoint is preserved as `ReusableCompilation.before-producer.*`.

**Remaining:** `Checked` admission trees are still constructed explicitly. Automatic
dispatch from `PendingDerivation`, preservation of open merged runs, synthesis-aware mixed
runs, the other structural/retained-control cases and whole Shor certification remain.
No new full enclosing-program, independent outcome-column or resource-column certificate
is claimed here. The common semantic recursion is complete for the admitted fragment;
the corpus-wide frontend is not.

## Loop-call continuation, 2026-09-07 UTC

[LoopCalls.md](LoopCalls.md) documents the new source substitution bridge and Rz-loop call
producer. The bridge handles all three loop forms and resolved forward identity nested calls.
Ordinary and guarded call adapters preserve the child packet's frame, resource and error
guarantees. Capture checks and the actual target scoper remain explicit.

`ScopedRzLoopCall` builds a complete child packet internally from syntax checks and scalar
placement bounds, reusing the existing local truncation and loop rules. Exact/approximate
source-specification endpoints use the existing error emitter. The compiler allowance is
`n * 2*pi/2^k`; inherited source error is retained with an explicit continuity ceiling.

`RzLadderCall.parsed_spec` proves the quantum row already saved in the Primer `.qppm` for
`rzLadder(m + 1, b + 2, h + 1)`, using the actual parsed source and target gadget libraries
and the existing source phase theorem. A nonvacuous instance has positive compiler error
below one. Missing arguments and capture-producing arguments are rejected by the checks.

All **34 new exports** passed Lean checks and standard-axiom guards. The combined build passed
**9,091 jobs** with remote caches disabled and full file rehashing. At **20:19:06 UTC**, all
**1,797 manifest inputs**, including **872 actual target dependencies**, matched the checkout
and private snapshot. There were no missing/rejected exports, unresolved inputs, or hash
mismatches. [LoopCalls.validation.json](LoopCalls.validation.json) records the reproducible
evidence; run `validate_checked_calls.py --milestone loop-calls` to regenerate it. The preceding
9,084-job checkpoint is preserved as `ReusableCompilation.before-loop-calls.*`.

This completes the Rz-loop call producer under the explicit truncation policy. It does not
complete general synthesis-aware merged runs, automatic traversal of all nested target
bodies, reverse/nonidentity calls, or whole Shor certification. The saved-example theorem
covers a gadget quantum row under invocation, not the Primer's full program or independent
outcome/resource columns. The source bridge supports nested calls; that fact alone does not
constitute a general target nested-call producer.

## Checked-call continuation, 2026-09-07 UTC

[CheckedCallProducer.md](CheckedCallProducer.md) documents the new shared call producer.
`ScopedCheckedCall.packet` builds the quantum child packet internally from actual source/target
lookups, matching formals, exact arity, a syntax compatibility check, gate/backend checks and
scalar resource inequalities. The source bridge handles compound symbolic arguments without
assuming they were already literalized. The actual scoper gives each callee a fresh local
ancilla map and prevents private names from escaping. Ordinary and guarded call adapters retain
the child's applied-frame and approximation guarantees.

`ScopedCheckedCallSpec` transfers either an exact or an approximate source quantum row to the
ordinary error emitter's target row. Inherited source error is retained with an explicit
continuity bound. No child packet or target quantum-correctness theorem is a client premise.

`MeasAdderCallProducer` certifies the real parsed `gidneyInterior(j + 1)` for every natural `j`,
using a library generated by the actual compiler and satisfiable resource intervals. It also
rejects a changed target body and a missing argument. All **24 new exports** passed their
individual Lean builds and standard-axiom guards. The combined build passed **9,084 jobs** with
remote caches disabled and all files rehashed. At **19:23:35 UTC**, all **1,786 manifest inputs**
matched both checkout and private snapshot, including **865 actual target dependencies**;
there were no mismatches or missing/rejected exports. The reproducible report is
[CheckedCallProducer.validation.json](CheckedCallProducer.validation.json), generated by
`validate_checked_calls.py`. The previous combined snapshot is preserved as
`ReusableCompilation.before-checked-calls.*`.

This is a completed producer for a restricted call class, not the whole pending producer.
The source bridge currently excludes loop-containing and nested callees. The instantiated
body must be an exact coherent run, and compilation/substitution compatibility remains a
kernel-checked syntax obligation. Full traversal, semantic compatibility when merging changes,
general synthesis-aware mixed runs, and all three complete Shor certificates remain unfinished.
The example theorem concerns compiler output in memory; it is not a new certificate for the
entire measured-adder program or its separately saved `.qppm` file.

## Guarded compilation continuation, 2026-09-07 UTC

[GuardedCompilation.md](GuardedCompilation.md) records the completed retained-control extension.
Seven new library modules supply read-only record access, nonzero-error conditional lowering,
guarded fresh-resource composition, actual source/allocation packets, preserved ascending loops,
structural source classicality, and source-specification transfer for data writer postconditions.
The quantum budget is compiler error plus the written resource-map continuity times source error.
Measurement writes and repeated control reads now have distinct, proved structural obligations.
The complete retained marginal, including data/classical correlations, is covered by the frame
and retained-error theorems. Existing coherent capsule statements were preserved.

`GuardedCompilation.lean` constructs a complete packet for a parametric conditional Rz loop
using the existing local rule, actual compiler, explicit truncation policy, and scoper. It
checks repeated reads, rejects overwrites, and transfers an assumed-proved source quantum row.
A nonzero compiler-error instance has allowance below one. It is a contract regression, not
a new whole-Shor certificate or a newly emitted production `.qppm`.

The final aggregate passed **9,079 jobs**, with **54 new guarded exports** accepted using only
standard axioms. At **18:32:31 UTC**, all **860 inputs in the actual target dependency closure**
matched both the checkout and private snapshot. Every private snapshot file also matched.
The broader manifest contains **1,771 inputs**, including historical cache extras: concurrent
main-checkout edits to `Compile/SignedPauliMatrix.lean` and `Examples/CompilerExport/AllFixtures.lean`
were outside the target dependency closure and are explicitly recorded, not discarded, in
[GuardedCompilation.validation.json](GuardedCompilation.validation.json). The ordinary broad
hash check reports its cache-input mismatch; it is not described as a clean all-input check.
The earlier builds/manifests are preserved as `ReusableCompilation.before-guarded.*` and
`ReusableCompilation.guarded-phase1.*` / `guarded-phase2.*`.

**The three requested milestones are not all achieved.** The guarded error-transfer theory is
implemented, but automatic traversal of the actual pending compiler and hygienic gadget calls
remains unfinished. General synthesis-aware merged-run production and remaining structural
dispatch still need integration. No complete Shor audit, full Shor outcome column, or full
Shor resource column is newly proved. The next implementation belongs in the shared producer,
with source/target lookup and substitution provenance, not more per-program quantum lemmas.

## Descending-loop continuation, 2026-09-07 UTC

The current extension is documented in [DescendingLoops.md](DescendingLoops.md).
`ScopedCheckedRunBackward` derives past-resource preservation from the existing compact
run rules. `ScopedCheckedRunLoops` uses it to construct a complete descending-loop packet
from syntax checks, fuel, and scalar layout bounds, including zero-trip loops and the actual
printed body normalization. The generic source proof is the only quantum premise supplied
to `ScopedCheckedLoopSpec`'s exact/approximate saved-file endpoints.

Inherited source error remains explicit: the scalar continuity ceiling is
`(576^N)^n * 2^(1+p*n)`, with merged length `N`, iteration count `n`, and record pitch `p`.
The new body backend is exact; arbitrary synthesis inside a merged run remains outside it.
`DescendingH` reuses the existing Primer source theorem and pins the generated saved file.
`DescendingHResources` proves the saved nine-field resource row, using its actual finite sums,
and derives the quantum theorem's capacity condition from the saved embedding expression.
The generator uses the existing delimiter-aware authored contract reader for resource rows.

The final aggregate build passed **9,071 jobs**. All **36 new guarded theorem exports**
were accepted with standard axioms only. The final two-sided hash check at
2026-09-07 17:18:44 UTC matched all **1,763 inputs**, with zero mismatches.
The generator's render/parse and strict resource checks and all three snapshot-helper tests
also passed. Phase 1 stopped at an unfinished scalar record-width equality; the completed
proof passed in phase 2. A concurrent change to `HoareModExpPreparationHandoff.lean` required
one snapshot refresh; phase 3 passed again with a clean hash check. Phase logs and manifests
are preserved as `ReusableCompilation.descending-phase1.*` and `.descending-phase2.*`.

The previous validated checkpoint below is retained as history. Full AST dispatch, nested
structural production, recursive
gadget provenance, retained-record invariant threading, and all three full Shor audits remain
unfinished; no new whole-Shor certification is claimed.

## Previous reusable proof continuation, 2026-09-07 UTC

See [ReusableCompilation.md](ReusableCompilation.md) for the current API and coverage.
The final combined extension build passed **9,062 jobs**. The post-build hash check matched
all **1,737 inputs** on both sides of the private snapshot, with zero mismatches, at
2026-09-07 02:35:22 UTC. The manifest, log, and hash result are
`ReusableCompilation.before-structural.sources.json`,
`ReusableCompilation.before-structural.build.log`, and
`ReusableCompilation.before-structural.source-check.json`. Snapshot membership is not a program proof count.
All checked proof exports passed their axiom guards. The later historical sections below
are not the current gap ledger.

Validation history is preserved: phase 1 passed 9,014 jobs; phase 2 failed on a stale Grover
caller of `PrimitiveItemsCertificate.certificate`; repairing its arguments without weakening
the theorem restored the 8,976-job DJ/Grover baseline in phase 3. Phase 4 passed 9,062 jobs,
but its final hash check detected a concurrent addition to the shared `Audit/Hoare.lean`
import list. Refreshing the snapshot and repeating the aggregate build passed again, and the
final two-sided hash check is clean. No unrelated shared edits were reverted.

- `ScopedCheckedRunIntervals` derives a merged run's allocation, frame, freshness, and
  channel proof from two executable checks, fuel bounds, and four scalar intervals.
  Positive T's three reserved raw sites and two prepared scoped sites remain distinct.
- `ScopedCheckedRunSpec.exact_source` and `approximate_source` combine that producer with
  the existing source quantum proof. No intermediate target correctness premise is supplied.
  `MeasAdderMechanical.compiled_spec` reuses the parsed `gidneyInterior` source theorem.
  `MeasAdderMechanicalArtifact.compiled_spec` additionally pins the generated saved file,
  its definitions and quantum row, and its actual normalized/scoped execution. The saved
  resource admission is now complete in `MeasAdderMechanicalResources.compiled_spec`:
  the saved row's `Fits` condition derives every placement inequality. All nine resource
  fields are proved against the actual compiled/scoped body. The admitted capacity is
  `3*i+118 <= dim`; a family of valid placements and rejection of `i=1,dim=8` are proved.
  This is a selected gadget, not the whole measured adder. `ReservedCostFold` proves an
  equivalent faster reservation/width fold; a kernel syntax pin connects the materialized
  finite body used for reduction to the actual compiler output.
- `ScopedApproximateSpecTransport` transports an already approximate source using a general
  clean comparison witness. The target allowance is `Ec + LJ*Es`, with `LJ` covering the actual
  resource-map and witness-reset continuity. `InputLocality` proves clean VM inputs for all
  ket/writer constructors from spatial bounds, including actual bound sum/tensor contexts.
  `PrimitiveAmplificationBounds.checkedRun_reset_le` derives the conservative scalar ceiling
  `576^N * 2^(1+3*P)` from the same checks/layout, where `N` is merged run length and `P` is
  actual preparation count. `ScopedCheckedRunSpec.approximate_source_ceiling` consumes it
  directly; no per-program matrix-norm calculation is required.
- `RzLadderMechanical.parsed_artifact` proves the existing saved Primer Rz ladder quantum
  row under explicit truncation. `ScopedInheritedRz.compiled_spec` proves a separate actual
  `.prog`/`.qppm` pair with source allowance `1/16` and additional compiler error `n*2*pi/2^j`;
  its written total is `n*synthEps[j+1] + 2*(1/16)`. The inherited factor 2 is proved.
  `written_error_below_one` proves that the admitted `n=1,j=4` witness has positive total
  written error below one; the new file is not restricted to an allowance above one.
- Exact retained-classical conditional marginal preservation is proved in
  `RetainedConditionalFrame`; whole-program invariant tracking remains separate.
- The source reader now accepts and retains postcondition `within` bounds. Source/target
  readers reject malformed, duplicated, or misplaced bounds. In particular, a target input
  bound can no longer be silently moved onto its postcondition. The focused parser checks
  passed 27 guards and two actual-source kernel pins.
- A generated measured-adder audit exposed a shared emitter slicer bug: an unindented blank
  line ended a spec before its quantum clauses. Both shared Lean and OCaml paths are fixed
  and passed focused synthetic/actual-source controls; canonical artifacts have not been
  regenerated here. The generated separate MeasAdder audit retains the complete source row.

The [read-only source-clause census](SourceClauseRetentionCensus.md) found 16 saved rows
missing both quantum clauses (13 MeasAdder, 3 Lookup), plus a Shor target parse failure
caused by placing an error suffix inside a multiline assertion. It covers 19 mapped
Examples pairs, with 119 complete source rows; ModMult's source parser failure is excluded.
These are clause-presence results, not semantic proof counts. The refreshed paper census
retains Gidney 2025's 26/24/two-target-failure and Cain–Xu's 35/33/two-target-failure results.
The current GE2021 source fails parsing at `GE2021.shared.prog:1454` (late `define geModStep`),
so its previous 36/34/two-missing results are historical, not current admitted coverage.
The report records current input hashes. The [OCaml multiline emitter repair](MultilineQuantumEmission.md)
passed actual-source and cross-parser checks. It also fixes compound continuity precedence,
wrapped annotations, inline binders, and omission of added compiler error from authored
probability budgets. Canonical files remain unchanged.

The production compiler theory and clients are still not an automatic certificate producer
for every source AST. Full Shor needs recursive QROM orchestration, retained-record invariant
composition through feed-forward, and selected proved symbolic/controlled-angle synthesis.
The new generic endpoints above transfer the quantum column; they do not turn eight printed
obligation names into proofs of probability/resource columns. `parity: 1` is restored-clean
interpreter embedding metadata, not a proved SSA VM syndrome resource budget.
The [structural producer design audit](ScopedProducerDesign.md) identifies how to reuse
`PendingDerivation` for this remaining work. It is a proposal, not an implemented dispatcher;
the actual maximal pending runs must be retained across source sequence nodes.

The isolated verification workspace is
`C:/Users/yezhu/.codex/scratch/FormalRV-complicated-build-20260906`. The snapshot helper copies
current source dependencies and stamps only private macro readers with external-input hashes,
so changed `.prog`/`.qppm` inputs cannot silently reuse stale reflected ASTs. Main proof files
are not modified by these stamps. No commit, staging, or broad corpus regeneration was done.
The production Lean emitter's guards also passed after building its imports, using
`lake env lean -M8000 scripts/EmitQppmExamples.lean` without `--run`; this did not write the
corpus. Focused OCaml emission and independent Lean recurrence controls passed separately.

## Previously completed DJ/Grover baseline

The canonical DJ/Grover program rows passed the combined 8,976-job build on
2026-09-06, including all eight obligations, state/outcome transfer, resource rows,
and nonvacuous witnesses. All 751 checked inputs matched the workspace.
See [ComplicatedPrograms.md](ComplicatedPrograms.md) and the combined Lean entry point
`FormalRV.Audit.CompilationApproximation_2026_09_05.ComplicatedPrograms`.
The remainder below records the earlier checkpoint.

Updated 2026-09-05. No commit has been made. This shared checkout contains concurrent
unrelated work, especially GE2021 and system compilation; do not revert or stage it as part
of this task. The older 3921-job checkpoint is superseded by the semantic-transfer work below.

## Objective and invariants

Derive the compiled specification from proved source specifications and local gate compiler
certificates. Preserve parameters, loops, and calls. Apply local software frames before the
gadget theorem returns. Keep target budgets and the eight compilation demands in the same
`.qppm` file. Source proofs may be assumptions; target correctness and whole-program compiler
error may not be assumptions disguised as local proof obligations.

## Current completed proof path

- `PendingCertificate.Certificate.sound`: actual pending-compiler graph induction from local
  rules, through sequences, loops, conditionals, embeds, measurements, and finite call trees.
- `CheckedCompilation.Verified.sound`: actual denotation and source-to-target quantum
  specification transfer, using the eight visible obligations.
- `SemanticCompilationWithRecords.Verified.sound`: extends that result to one comparison
  state satisfying BOTH quantum and classical postconditions, plus explicitly bounded actual
  outcome probabilities. Classical resource locality and retained outcome records are checked.
- `OutcomeError`, `OutcomeForget`, `OutcomeTransfer`, and `OutcomeBudget`: continuity of the
  actual Born/event interpreters, readout invariance under resource forgetting, and probability
  error derived from certificate soundness. No whole-program error premise is added.
- `ApproximateSourceCompilation.compiler_correct`: reuses an already approximate source
  quantum proof. The written target budget must cover compiler error plus the source error
  times an explicit resource-map Lipschitz bound. This additional endpoint is quantum-only;
  the combined state/classical/outcome endpoint above currently starts from exact source
  semantic columns.

The state convention is `norm(actualOutput - comparisonState) <= epsilon * norm(inputDensity)`
using the existing full-register L2 operator norm. Probability tolerance is absolute. For
basis-writer inputs and events of width at most `dim`, `2^(2*dim) * epsilon` is a proved loose
probability bound. Normalization and event-width obligations are explicit, not inferred from
successful parsing. For identity resource maps, source and compilation errors add.

## Same-file specification surface

The quantum annotation remains `within ||.|| <= expression`. Outcomes now support
`within probability <= expression`, including multiline conjunctions. The parser rejects
malformed, duplicate, misplaced, and empty annotations and annotations on `outcomes none`.
The macro exposes the parsed outcome budget alongside the existing eight checks.

Lean and OCaml emitters write the conservative probability budget for approximate rows with
nonempty outcomes and recognized basis input. An explicit valid expression may replace it.
Unsupported normalization is refused. `ProbabilityBudgetExpression` proves evaluation and
well-formedness of the exact emitted expression. Parsing/emission alone does not certify it.

Four canonical program rows have probability annotations: Shor and the three large audit
programs. The Shor budget theorem pins its actual input, event, and expressions; this is budget
coverage, not a whole-Shor compiler proof.

## Concrete proof clients

- `Examples/Primer/RzLadderSemanticCompilation.lean`: actual parsed parametric Rz ladder,
  existing proved source postcondition, local truncation policy, written nonzero state budget,
  and all eight visible checks. Includes the combined semantic endpoint.
- `Examples/Primer/NparHCompiledSpec.lean`: actual parsed parametric H loop, existing source
  proof, three local quarter certificates per H, loop composition, and applied local frames.
  It no longer assumes the whole loop's lowering. Includes an admitted placement witness.
- `Examples/Primer/MzArtifactCheckedCompilation.lean`: actual source/printed PPM measurement,
  source quantum proof, source outcome proof as a premise, and exact cos²/sin² outcome transfer.
- `ApproximateMeasurement{Certificate,Checked,Artifact}.lean`: paired actual `.prog`/`.qppm`
  program with a symbolic approximate Rz loop followed by measurement. Given the source state
  and outcome proofs, derives the target state and probability specs from local certificates.
  The actual program parser's record origin, raw compilation, printed normalization, and
  denotation are pinned. Every positive loop count admits a precision with positive probability
  budget below 1/2, so the construction is not restricted to vacuous error bounds.
- `OutcomeSemanticsControls.lean` and `OutcomeSpecParsing.lean`: insufficient/zero probability
  budgets fail, sufficient ones pass, and malformed surface annotations are refused.

Existing gate/Pauli-frame/quarter/T libraries are reused. The previous completed positive and
negative T injection channels, symbolic allocation, retained-data closure, and capture-avoiding
call/reverse-gadget repairs remain in the verification target.

## Loop allocation repair

Review exposed nonzero-lower-bound overlap and loss of symbolic nested-loop footprints.
The Lean compiler now allocates by iteration ordinal and preserves expressions containing
free parameters. It refuses binder-varying pitches and captured lower bounds/resource bases.
`LoopOrdinal.lean` proves accepted allocation invariants and checks actual nested allocated
sites, empty loops, refusal cases, and explicit legacy counterexamples.

OCaml ordinal/symbolic handling and capture refusal have regression coverage. Its broader
endpoint-bound logic is not proved equivalent to the Lean implementation. The legacy Lean
successful-compilation theorems retain their statements and pass with updated guard proofs.

## Reproducible verification

Run from `C:/Users/yezhu/Documents/FormalRV`, the Lake/Git root one directory above this
workspace, with one team Lake build at a time:

```powershell
$env:LEAN_NUM_THREADS = '2'
lake build FormalRV.Audit.CompilationApproximation_2026_09_05.Verification
```

The final integration build **passed all 3963 jobs**, including every public endpoint's
axiom check (`semantic-verification-final-build.log`, exit 0).
The preceding semantic foundation passed 3877 jobs (`semantic-foundation-final-build.log`);
the earlier pre-semantic checkpoint passed 3921 jobs (`verification-final-build.log`).
Public endpoints have `#verify_clean` checks allowing only Lean's standard `propext`,
`Quot.sound`, and `Classical.choice`; no custom axiom, `sorry`, or `native_decide` is introduced.

Latest artifact/regression snapshot:

- `semantic-final-outcome-budgets.log`: 395 spec blocks / four explicit probability budgets
  agree between Lean and OCaml.
- `semantic-final-clause-transfer.log`: 21 artifacts pass; five GE2021 rows differ from their
  current source (`gModExpIdealLoaded`, `gMultiplicationRwLoaded`, `gMultiplyAddRwLoaded`,
  `gLaRwAtLoaded`, `program`). 215/395 rows have complete source triples; 180 do not.
- `loop-allocation-corpus-check.log`: 21 byte-identical regenerated artifacts, one GE2021
  difference, zero refusals. GE2021 was concurrently edited and was not overwritten. This
  supersedes the earlier all-22-agree result; it is a snapshot, not corpus certification.
- `outcome-emitter-ocaml-check.log`, `loop-allocation-ocaml-check.log`: pass.
- `loop-pitch-denote-check.log`: legacy Denote compatibility passes.

Cleanup note: automatic approval review rejected deletion of the task-created
`compiler/_build_outcome_review` directory with only `blocked by policy`. Its path and idle
status were verified, but the directory remains intact. Regression sources and logs remain.

## Scope and continuation

The generic semantic transfer and concrete clients above are implemented. This is soundness
of actual compiler certificates, not automatic construction of certificates for every accepted
program and not a verified equivalence theorem for all OCaml implementation branches.

Large examples still require concrete certificate trees and execution/resource placements.
The eight printed `verify` clauses are demands, not proofs. The known DJ raw-artifact pin and
dimension/resource-contract issue, LP2's unbound budget indices, and full VM cost/SSA lifetime
verification are separate outstanding work. The current PPM physical record embedding has
not been migrated to a universally zero-based surface notation.

Opaque synthesis requires a proved local implementation rule. Approximate demonstrations
use an explicit proved truncation policy. No production synthesis oracle is assumed correct.
Data coverage, definition/fuel coverage, parameter bindings, clean resource placement, and
resource-map preservation remain explicit. The measurement adapter's clean syndrome premise
is not a proof of all global VM freshness conventions.

Detailed theorem design and bounds: `SemanticTransfer.md`.
Earlier compiler capsule architecture: `QParamSpecPPM/COMPILATION_APPROXIMATION.md`.
