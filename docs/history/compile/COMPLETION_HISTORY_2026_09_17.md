# Finite completion plan — 2026-09-07

This is a proposed finish line following the user's request to avoid open-ended work. It does
not claim that the outstanding milestones are already proved or silently reduce the requested
parametric/general-code scope. Proof-gate counts and example counts are regression evidence,
not percentages of compiler correctness.

## Intended theorem and boundary

For a well-formed supported QPPM program, every admissible parameter environment, a valid
declared stabilizer code, and every logical input (including entangled spectators), certified
compilation produces QEC whose decoded quantum instrument and source-visible classical records
equal the source instrument. Branch weights are included. The proof accounts for exact
ancilla bands, initial states, branch-dependent active bindings, signed merged checks, abstract
syndrome extraction, and final logical outputs. Loops and gadget calls remain parametric.

Magic delivery and syndrome extraction have explicit ideal service semantics. Symbolic ppmrot
remains a primitive with an explicit mathematical contract. This QPPM-to-QEC finish line does
not require noise thresholds, distance-preserving surgery, geometric routing, magic-factory
fidelity, or a quantum proof of the later sysprog implementation. These would be separate goals.

## Current work direction (2026-09-17)

The actual OCaml walk now exposes finite `lowering_plan` evidence instead of requiring the
Lean walk to rediscover its decisions. Each node retains source/emitted syntax, entry/exit
bindings and four counters, loop pitch and the selected native call summary. Capturing is
optional; failed probes do not publish partial trees. `export_plan` serializes the complete
private metadata and associated QEC. The native recursive CCZ, preservation and loop fixtures
have 15, 10 and 7 nodes including main; a billion-depth witness does not enlarge the plan.
Lookup exports three finite body plans. The full native suite and unchanged positive corpus
pass (`lowering-plan-suite.log`, `lowering-plan-corpus.log`). Root association is checked by
Lean; it is not a semantic check of every intermediate snapshot. M5 still needs that plan
validation and decreasing-rank replay closure, followed by whole-file correctness.

The review-script audit also reproduced a real automation defect: four raw-proof filenames
were passed to one Lean invocation, which exits with "Expected exactly one file name".
The script now invokes each file separately and includes the new native-plan artifact and
checks. This is a verification-pipeline fix, not an OCaml miscompilation.

The native-plan Lean integration passes (`lowering-plan-lean-final.log`, 4,063 jobs).
The actual recursive CCZ fixture checks raw source/target linkage, its finite self summary,
all four solved widths for every natural rank, and the distinct reserved/active guarded-port
snapshots. Missing/duplicate roots and a changed emitted body are rejected. These assertions
inspect the exported plan; they do not certify every transition. No unfinished proof or new
axiom is introduced. Character-list reflection preserves Unicode and avoids costly kernel
comparison of long UTF-8 literals; ordinary exporter output remains byte-identical.
All five repaired direct Lean invocations pass (`review-multifile-fixed.log`), re-reading
the external source/target artifacts. This is a targeted review, not a full root build or a
complete run of the example-review script.
The final full native suite also passes (`lowering-plan-suite-final.log`), including 7,560
recursive source/target traces, 30 mixed-record return traces and 6,256 signed-code controls.
No new OCaml miscompilation was found in this increment.

The native recursion stub is now the pure `Rules1.recursive_stub` function, shared by the
zero-width probe and solved-width pass. Its checked recursion contract supplies the gadget
name, formals and rank; all four resource widths remain separate. Native tests exercise all
eight effect combinations with the rank in either position, the actual call arm and printed
QEC round trips. `RecursiveStubReturn.certified` derives record and port return histories for
the SAME input cursor on every output branch of an executable replay receipt. It accepts an
independently checked effect table and reuses the existing history relations. The actual
recursive CCZ example supplies its receipt at depths 0–2. All seven generic gates and ten
example gates pass (`recursive-stub-lean.log`, 3,945 jobs). This is a tested compiler refactor
and joint return adapter, not closure of the open-body/rank induction or M5.
The full native suite passes (`recursive-stub-suite.log`), including 7,560 recursive traces,
30 mixed-record traces and all signed-code regression comparisons. Regenerating 31 corpus
sources preserves all 26 positive QEC artifacts and five negative controls
(`recursive-stub-corpus.log`). Fresh CCZ fixture AST/QEC exports are byte-identical to the
Lean-checked artifacts (`recursive-stub-fresh.log`). No new native miscompilation was found.

The preparation side of the recursive return now derives its finite port history from sparse
replay, including a direct adapter for executable-checker receipts. Native tests cover T, Y+
and all three CCZ ports, guarded restoration, and partial overwrites. The actual recursive
CCZ/guarded-overwrite example exposed a missing `skip` case in the Lean QEC reader; this is now
fixed and checked against the generated bytes. Its depths 0–2 construct their replay receipts
and exact final port maps in Lean. The generic return theorem is uniform, but these concrete
body certificates are finite; construction of the general recursive body still keeps M5 open.
The targeted integration build passes (`recursive-port-integration.log`, 4,255 jobs), including
11 generic port-history gates, nine new example/reader gates and existing raw-file clients.
All 15 native preparation-return controls and accepted QEC round trips pass; the new recursive
example also passes native traces at depths 0–3. Fresh exported AST/QEC artifacts are identical.

The common recursive record summary now models the namespace barriers emitted by native
recursive stubs. `RecursiveReturnHistory.inferred` constructs the actual branch's finite
record extension from sparse replay and inferred source effects. Exact recursive record
histories are no longer an input to that return theorem. The existing selector, substitution,
masking and call-return interfaces support the barrier without changing their theorem
statements. This closes the missing record-summary representation, not M5: constructing the
finite open recursive body and closing its replay proof by decreasing rank remain necessary.
Actual-example checks and native guarded/rewrite controls accompany this change.
Validation is complete for this increment: `opaque-return-final.log` passes the targeted Lean
integration build, including eight history theorems and 12 example checks. Ten native boundary
controls, 30 new replay traces, the existing recursive matrix and actual Lookup pass. Corpus
regeneration changes no positive QEC artifact. The code-derived recursion target records the
exact validation scope and remaining replay premise; M5–M8 remain open.

Reviewing the existing Lean code checks against OCaml exposed two native admission bugs.
`Code.check_wf` accepted logical X representatives that anticommute with one another, and
accepted commuting stabilizer rows whose signed product is `-I`. Both malformed sources
passed the real `prepare_qec` command; their exact outputs are archived as
`AnticommutingLogicalXBefore.qec` and `InconsistentSignedCodeBefore.qec`.
The native gate now checks same-axis logical commutation and carries the Pauli phase through
binary elimination. The regression compares 3,000 commuting signed row families with an
independent finite-group enumeration, twice each including a machine-word boundary; valid
signed/redundant declarations remain accepted. This fixes the production gate, not a new
universal refinement proof of OCaml's elimination implementation. M5–M8 remain open.
All 12 `CodeBasisGate` Lean gates pass against the archived native outputs and their source
declarations (`code-basis-lean.log`); the full native suite and unchanged positive corpus pass.

Recursion report export now includes the actual source AST and a source-multiplicity gate.
`ReportedSourceMultiplicity` reuses `SelfCallMultiplicity` to prove that every parameter
environment has at most the reported number of immediate self entries. A counterexample
replaces the actual second-rank binary report with internally consistent unary formulas:
the old numerical and rank checks accept it, while the new source-bound check rejects it.
This identifies a missing report-to-source obligation, not a new OCaml solver bug. The
exporter now generates that obligation automatically for RecursiveLoop, RecursiveRankSecond,
RecursiveTrailingCost and Lookup. Existing source/rank/quantum interfaces remain unchanged.
The adapter is small and reuses the existing counter proof; no duplicate counter is retained.
The shared counter now checks the loop span rather than demanding two constant endpoints.
Two proved folding rules connect symbolic common-base subtraction to the native arithmetic,
including `d <= j < d+2` and reversed empty spans. General accepted-output coverage and the
per-operation recursive history/layout connection remain open; M5 is not complete.
The native replay matrix now covers these shifted/empty loops: all 7,560 source/target traces
and the actual Lookup runs pass. All 26 positive corpus artifacts remain byte-identical.
The targeted Lean integration also passes (`multiplicity-final-lean.log`, 4,317 jobs),
including all new report/source-count gates and arbitrary-context shifted-span proofs.

The compiler review found and fixed a missing descending-loop scope fact in `Rules1.lower_in`.
A descending consumer of an earlier measurement loop's `c[j]` was rejected because the
compiler never registered `0 <= j < n` for that body. `DescendingRecordRead.qppm` reproduces
the refusal through the real exporter. The fix supplies the same range context used for
ascending loops. Native tests cover 66 exact reverse-order record traces and still reject
out-of-range reads; the raw-file Lean client relates each selected pair to its producing
measurement for arbitrary loop lengths and executed trips. This fixes a false refusal,
not a previously accepted wrong quantum circuit.

`ArtifactFileQuantum` connects independently read QPPM/QEC text to the existing common
`FileQuantum` checker, including unused allocation slots. The older `ArtifactQuantum` dense
API remains compatible. `ArtifactGapQuantum` proves acceptance and quantum correspondence
for the actual printed `ParameterGap` files at every natural parameter and sufficient fuel.
Its proofs use the printer-normalized parsed tree, rather than assuming equality with the
exporter's AST. Raw wrong-delivery and reused-band controls parse and are rejected. This
closes the raw sparse-allocation connection for this example and supplies the generic sound
entry point; general accepted OCaml lowering-to-replay completeness is still M5 work.

`ReportedTargetConstruction` connects the actual checked recursion report to uniform target
decoding without assuming that the rank is the first formal. It checks emitted self-call
arguments against the report, establishes positivity from parameter loops, and reuses the
existing full-callee-entry rank-decrease theorem. It constructs both body/call decoding and
stability under additional syntax/call fuel. `ReportedTargetExamples` checks the raw source
and emitted QEC for `RecursiveRankSecond.qppm`, proves all-depth/caller/base decoding, and
also admits the actual Lookup report/export. Missing guards, misplaced/nondecreasing rank
arguments, rank shadowing and an invalid report are refused. This closes the target constructor's
rank-position restriction for report-admitted syntax. Source-history completeness from native
lowering, broader call dispatch, and the remaining whole-file milestones are still open.

`ReportedSourceConstruction` now supplies the source counterpart from the same actual report.
It checks normalized source argument values against reported edges, proves rank decrease after
full caller evaluation/formal binding, and constructs source expansion readiness and extra-fuel
stability at any rank position. The second-rank fixture now uses `d+0` and `d-(0+1)`; native
preparation produces identical QEC, and both source/target proof clients pass. The actual Lookup
source also passes. Runtime guards do not establish positivity. This removes the corresponding
source-side admission restriction, but readiness/decoding alone does not establish source-history
or quantum correspondence; those remaining M5 obligations are unchanged.

Auditing the source-index boundary exposed a native parser miscompilation: `2^3^2` was
parsed as `(2^3)^2`, contrary to right-associated power. In a real R1 run this emitted a
64-iteration measurement loop instead of 512 iterations. `Qppm_parse.parse_pow` now splits
at the first top-level caret. The shared older Lean program parser uses its existing
`splitFirstTop` helper for the same rule and preserves explicit parentheses. The native
regression checks arithmetic grouping, the symbolic tree, retained-loop structure and all
1,024 record slots. `PowerAssociativityBefore.qec` preserves the actual wrong output.
This is an OCaml parser fix, not a change to the intended arithmetic or loop semantics.
The independent reader now handles conditional source indices, including nested arithmetic,
array indices, source loop bounds and rotation fields. This extension exposed two additional
native parser defects: axis letters inside index identifiers were split as Pauli factors,
and spaces inside rotation resource bounds were split as separate bands. Both rejected valid
parametric sources. The native splitter now respects bracket nesting in both places.
`ConditionalIndices` independently reads the actual source and emitted QEC and reuses
`SourceIndex.sound` to prove equal loop bounds and measured qubits for every variable/array
environment. This is an index correspondence result, not whole-file quantum completeness.

`ArtifactQuantum.certify` now feeds independently read `.qppm` and `.qec` text directly to
the existing whole-file quantum checker. `ArtifactQuantum.Certificate.correct` connects
those same file contents to source and target quantum executions for arbitrary logical inputs,
initial classical records and measurement outcomes, at every sufficient execution budget.
Code/encoding, allocation, preparation, source bounds and virtual layout evidence come from
the existing checker; none is replaced by a new axiom or an OCaml-exported AST. This closes
the generic raw-file-to-quantum-certificate interface. It is conditional on successful
certification and does not prove universal native compiler acceptance. Reader coverage,
production CLI integration, uniform recursive completeness and M8 refinement remain open.

`ArtifactQuantumChecks` reaches this endpoint with the actual RotationContext files at exponent
3 and proves execution correspondence for arbitrary logical inputs. Its two one-line QEC
mutations still parse but are rejected: preparation is moved away from the merge ancilla,
or logical Z is changed to logical X. These are checked negative controls, not newly discovered
OCaml bugs. The all-exponent sparse-replay result remains distinct from this finite quantum
acceptance check; no universal acceptance or milestone closure is inferred from the examples.

Reviewing the quantum endpoint's distinct-family premise exposed an accepted OCaml API defect:
`Rules1.compile ~fam:"LogicalAncilla"` emitted duplicate data/magic family declarations. In the
two-operation counterexample, preparing a T state and measuring the source data both address
`LogicalAncilla[0][0]`, with zero refusals/unresolved producers/lost operations. The public
compiler entry now refuses that reserved data-family name; default and custom distinct names
remain supported. The ordinary CLI uses the default, so this is an API-configuration defect,
not a claim that the shipped examples exhibited it. The guard discharges this concrete admission
gap; it is not a proof of the remaining implementation refinement.

The raw-source boundary is connected to the actual call-return counterexample through the existing
independent `ArtifactRead` reader. It reads gadget declarations and calls, checks duplicate names,
and preserves explicit identity/shift maps. `ArtifactTraversal.certify` feeds the independently
parsed source and target into `ConstructedTraversal.certifyAllocated`; exported OCaml ASTs are
not inputs to this entry point. This structural/allocation endpoint remains separate from
`ArtifactQuantum.certify` and is not a universal acceptance proof.

`ArtifactCallConstruction` now kernel-checks acceptance of the corrected actual `.qppm`/`.qec`
pair and rejection of its preserved wrong-record `.qec`, as well as duplicate declarations and
malformed call maps. Its source/target parse equations are proved independently; reflected target
trees are only data candidates. `ArtifactTraversal.certify_isSome` connects these equations to
the existing traversal/allocation check without another lowering model. The older Lean parser's
runtime compatibility tests also pass. This closes these concrete raw-call regressions, not M5
or whole-language M6 coverage.

The independent reader now also covers parameter branches (including negated bit tests),
descending/head-first loops, embeddings, inverse gadget names and source/target `ppmrot` fields.
`ArtifactControlRead` proves exact source-tree associations for the actual recursive-port,
control-name, descending-call and embedded-preparation fixtures. `ArtifactRotationRead` proves
both file associations, compares the parsed target against the existing symbolic receipt and
derives raw-target decoding for every target context. Sign, exponent, rounds, scratch bands and
commutation metadata are retained. These remove concrete M6 grammar gaps; they do not prove
uniform recursive source histories or whole-file quantum correctness. The remaining raw-file
coverage audit includes extended source expressions and specification sections, followed by
production CLI integration and uniform acceptance at the canonical quantum endpoint.

For this actual rotation example, `ArtifactRotationRead.certified_from_empty` additionally
derives source-to-emitted-target sparse replay for every natural exponent and source fuel,
including both runtime-guard outcomes. `raw_source_replayed` and `raw_target_replayed` tie that
same replay tree to the independently read source and target files. Initial-state obligations
are discharged; intermediate cursors and histories are generated by the existing receipt.
This closes the source-replay connection for this fixture without another lowering model.
General recursive acceptance and uniform raw-file quantum certification remain open.

This review exposed a parser error: unknown call maps silently became identity in OCaml and in
the older Lean reader; the latter also replaced failed shift-expression parses with identity.
Both now reject unsupported/malformed maps explicitly. The older Lean reader also rejects
duplicate gadget names, matching OCaml and the independent reader. Native parser controls and
the full OCaml suite pass; all 26 positive QEC artifacts remain unchanged.

The dependency-order review exposed another accepted OCaml miscompilation. With two gadgets
named `choose`, the source interpreter selected the first (a forward call measuring Z), while
the lowerer's readiness passes selected the second (measuring X). Independent source/target
replay failed. The parser, compiler AST entry and environment lowerer now explicitly refuse
duplicate gadget declarations. `DuplicateGadgetBefore` preserves the actual wrong output;
its independent Lean traversal rejection is the regression target. Unique declarations remain
supported in either dependency order. This is a source-admission defect, not a new restriction
on parametric loops, gadget calls or code families.

`ConstructedTraversal.certifyAllocated` now computes both source/emission receipts and the
per-operation allocation derivation directly from the source and emitted files. The production
placement rule uses four monotone resource spaces, so `ReservationProducer` computes each next
cursor from that operation's actual bands, checks local windows, and carries all guarded-body
reservations forward. Its general completeness theorem accepts every existing monotone
allocation derivation, permitting unused gaps without supplied intermediate boundaries.
`ConstructedQuantumCoverage.complete_allocated` consumes the computed result. This removes
the allocation-derivation input from that endpoint; universal acceptance for every admissible
valuation of successful OCaml lowering is still required for M5. Raw-file/CLI linkage and the
remaining M6–M8 requirements are unchanged.

The call-return review found an ordinary-size accepted miscompilation: a callee's exported
loop binder captured a caller argument or record base. Selecting `c[0]` then selected an earlier
`m[0]` measurement. `Rules1.protect_export_binder` now renames the bound export before inserting
caller expressions. `CallBinderCaptureChecks` rejects preserved native output from before the
fix and constructs the corrected trace from the same actual source; both versions pass resource
checks. `ReturnedRecordBinder` proves the general capture-avoiding endpoint rule. Native controls
cover 1,440 parameter/call placements. This discharges a concrete substitution obligation; the
universal accepted-lowering construction and whole-compiler correctness remain open.

The latest compiler-first review reproduced two accepted machine-integer overflow cases in
measurement allocation: a parent-syndrome width wrapped to zero, and the symbolic-parent
reservation wrapped despite each parent's width fitting. Both now use checked multiplication,
as does the paired-check/outcome width. `MachineResourceProduct` proves the guard's natural
bound and absence of word wrap, with both numerical counterexamples. This is the arithmetic
obligation at these call sites, not a proof of OCaml execution.

`RecursivePortConstruction` now constructs both source/emission receipts from the complete
native fixture for depths 0–3, checks whole-file allocation bounds/disjointness, and verifies
the final T port and latest record writers. No supplied call derivation is needed for these
instances. This is finite coverage; arbitrary accepted recursive lowering still needs the
universal construction. M5 remains open.

Compiler-first checkpoint: actual recursion reports and final lowering cursors now pass a
small Lean numerical checker for every environment. Lookup and the recursive regression
programs pass; the checker rejects the previous skipped-self-call reservation rule. Failed
probes cannot silently select zero-width frames. See
[the code-derived target](../../../compiler/RECURSION_CORRECTNESS_TARGET.md) for the precise proof
boundary: final cursor agreement is closed, while individual operation placement and recursive
source-history correspondence remain M5 work. M5 and whole-file correctness remain open.

The next compiler-first change extracts loop/call resource placement into one pure four-coordinate
OCaml module. Independent source/target replay now exercises 1,440 generated executions and the
actual Lookup example, checking operation order, record producers, magic ports and allocation
containment/disjointness. Three deliberate intermediate corruptions are detected despite unchanged
final counters. This is regression coverage and a smaller implementation boundary, not closure of
the remaining universal M5 proof. See the code-derived target for the exact tested scope.

The subsequent SharedParent review found missing parent syndrome ancillas in Lean's decoded
replay footprint. A kernel-checked counterexample and strengthened comparison close that
allocation-transport defect. `ReplayAllocationTransport.emitted_file_check` now constructs the
compared target decoding and preserves the whole-file resource-check result, with fixed file
declarations. The affected Lean clients pass (4,211 build jobs); native replay, four corruption
controls and all 26 positive QEC artifacts pass. This is not a new OCaml miscompilation. M5 still
requires deriving the original operation-placement windows and source-visible record/port
histories from accepted lowering; neither is an output of the new transport theorem.

The local-plan refactor now also uses `compiler/lib/local_plan.ml` in production: measurement
instructions, reservation endpoints and returned parity bindings share one plan; preparation
allocation, explicit state delivery and ordered source-port bindings share another. The old
mutable leaf allocators are removed. Replay coverage now includes T, Y+ and CCZ preparations
(4,320 cases), with explicit helper-plus checking and five corruption controls. This completes
the local-plan extraction step, not the two remaining universal M5 constructions.

Recursive return review also fixed unnecessary invalidation of caller ports when the callee's
inferred preparation effect is false. `EffectPortReturn.inferred_lookup` and the actual
`RecursivePortPreservation` fixture prove that such return lookups preserve their bindings for
every finite call derivation. A real preparation still installs the barrier. This closes that
specific return case; deriving the call-composition witnesses from accepted lowering remains
part of the open M5 work.

The user has requested faster compiler-first work instead of expanding the parallel Lean proof
infrastructure. Broad M5 proof expansion is paused. See
[the implementation refactor plan](../../../compiler/FORMALIZATION_REFACTOR.md) for the concrete
allocation counterexample, completed OCaml extraction, and three implementation-focused steps.
Existing milestone statuses and semantic boundaries remain unchanged.

## Milestone status

**M1–M4 are complete. M5–M8 remain open.** M2's common producer is
`DynamicFileQuantum.certify`; its execution, probability and coverage endpoints are
`DynamicFileQuantum.Certificate.correct`, `DynamicFileProbability.normalized`, and
`DynamicFileCoverage.complete`. The M2 completion entry below records the precise input and
supported-form boundary. The final M1 endpoint is
`LogicalEncoderComplete.generate_iff`: the finite reference generator succeeds exactly when
the declaration passes `checkCode`, has consistent signed dependencies, and satisfies
`finrank(stabilizerSpan code) + code.k = code.n`. This is a declaration-level coverage theorem,
with no supplied encoder, seed, normalization, rank witness or full-projector premise.
The progress sections below retain the earlier checkpoints; their open obligations are historical.
M3's final endpoint is `CertifiedInjectionInstrument.correct`: actual certified QEC execution
and its complete selected-data ideal T/Tdag instrument, including all weights and records.
The M3 completion entry records the supported-axis and service boundaries.
M4 adds `CertifiedRotationInstrument.correct` and `SelectedRotationInstrument.correct` to
the same common producer. See [ROTATION_CONTRACT.md](../../../FormalRV/Compile/ROTATION_CONTRACT.md) and the final
completion entry for exact symbolic-angle semantics and the implementation boundary.

The latest call-admission checkpoint additionally derives declaration resolution, independent
target-producer success at a derivation's budgets, and a complete structural compatibility-check
budget. `DeclaredCallConstruction.accepted` uses those results to derive the retained-call gate.
The latest framing checkpoint constructs that correspondence for the scoped compiler's leaves,
sequences, embeddings, runtime guards, parameter choices and retained ranges after finite
locality and binder checks. `ScopedCallTemplate` and `ScopedCallBackend` construct the retained
call receipt when the actual declaration matches the compiler's exact relative syntax. The newer
`ComparedCallTemplate` and `ComparedCallBackend` also link raw exported straight-line callees
through a finite normalization/shape comparison, covering preparation, surgery, frames,
conditional frames and symbolic rotations. `BodySyntaxComparison` now extends that comparison
through runtime guards and retained ranges, including lowered parameter choices.
`ComparedProgramSyntax` connects it to source replay, and `ControlCallTemplate` and
`ControlCallBackend` use it for control-containing callees. `EmittedSyntaxComparison` now
compares mixed surgery, preparation, calls, guards and ranges, while `DeclaredEmittedSyntax`
transports the entire common receipt to an accepted raw main body. The new
`HygienicTargetTransport.construct` preserves complete decoded bodies across cumulative/relative
callee environments, including nested calls, loops and guard reservations. A finite raw-table
check supplies all recursive body hygiene certificates. `NestedControlCallTemplate` connects
this transport to generated scoped callee histories under arbitrary enclosing resource frames.
`CommonCalleeSyntax` and `CommonCallBackend` now link common recursive callee receipts to raw
bodies, including nested calls and descending callee loops. `CommonEmittedCompiler.generate`
installs the ranked backend automatically. The latest coverage review fixes independent control
name supplies and derives statically selected choice receipts, with universal proofs for five
actual exports. A subsequent recursion review fixes loop-weighted self-call multiplicity and
proves immediate-child bounds for the actual Lookup body and disjoint recursive resource
envelopes. `RankedTargetConstruction.Certificate.body` now constructs raw recursive target
decoding by induction on the first parameter, without a supplied recursive decoding witness.
The actual complete Lookup program decodes with call fuel d+2 for every environment. Recursive
source-history correspondence and supported-form acceptance coverage remain open. See the final
checkpoint.

Latest M5 checkpoint: `DeclaredRecursiveRecordCompiler.lower` is now a common recursive
walk for declared-family receipts, including retained calls through an explicit admission
backend. `DeclaredCallBody.generate` uses that same walk for callee construction.
`GeneratedCallDispatchReplay.certifies` checks the entire actual CallLoop source from an empty
context, for every i and n and sufficient call fuel. That endpoint uses the fixture's refresh
backend. The newer `ScopedCallBackend.calls` has no fixed gadget, argument tuple or caller
counter, but requires an exact internal declaration match and a scoped callee body.
`ComparedCallBackend.calls` additionally accepts raw exported straight-line callee declarations;
`GeneratedComparedDispatch` checks the complete CallLoop source with its unmodified exported
gadget table. `GeneratedControlComparison` connects the complete raw loop/choice continuation
body to source replay for every trip count, and compares the complete guarded rotation body.
`GeneratedEmittedSyntax.Loop.raw_correct` now connects the entire unmodified CallLoop main
body to source replay for every i and n. The new common entry point
`DeclaredEmittedSyntax.generate` constructs its receipt after a finite emitted-syntax check.
`DeclaredCounterReturn.certificate` now constructs descending-loop receipts with retained
calls, and the common dispatcher installs that path. `CommonEmittedCompiler.generate` now
constructs callee linkage from those common receipts using a ranked recursive backend; no
client-supplied call-admission theorem remains in that entry point. Actual NestedCall and
DescendingCallee exports exercise it uniformly in their parameters. Supported-form acceptance
coverage remains open. M5 is not complete.

Current M5 endpoints: `PlacedRecursiveHistory.certifies_histories` constructs canonical
replay, returned contexts, exact histories and emitted decoding for accepted common recursive
lowering. `ScopedLoopLowering.lower` now also constructs a retained loop's body positions and
pitches from the caller and parsed body, with its second lowering checked against generated
resource budgets. `ScopedLoopLowering.Result.correct` and `Result.decoding` connect that result
to loop replay, complete caller return and emitted syntax. Per-iteration allocation/import,
resource-ordering and branch-history witnesses are no longer inputs on this path.
`ScopedLoopLowering.Result.correct_admitted` additionally derives the body semantic conditions
from an executable obligation-plan check and held lexical ranges. `correct_scoped` now derives
initial entry context, allocation readiness, and every iteration's lexical ranges and name
freshness from accepted lowering, caller invariants and one executable hygiene check.
`GeneratedScopedLoop` proves certification for every natural trip count and source fuel
through this interface. Caller validity, allocation and initial name freshness remain semantic
contracts. Uniform admission is a sound sufficient check; completeness for every valid
symbolic condition is still open.
`ScopedProgramLowering.lower` now dispatches source sequences into checked retained loops
and common recursive blocks. Its `Lowered.certifies` constructs replay, returned contexts,
allocation readiness and emitted decoding without intermediate-state or condition witnesses.
Three actual parsed programs now use this dispatcher, including sibling strided producer and
consumer loops. `ScopedProgramRecords.certifies` now also constructs a recursive record summary
and its exact branch executions from that same accepted dispatcher, together with the existing
returned contexts and emitted decoding. `RecursiveRecordSelector.resolve` now consumes retained
recursive summaries to construct symbolic last-writer selectors, with exact record lookup proved
against generated certificates. Its checked last-iteration rule preserves parametric syntax and
handles nested binder substitution. Checked scalar-row ranges also reuse indexed family
selection, including non-final writers and iteration-before-statement precedence. Capture-safe
family substitution now preserves complete histories beneath outer bindings. The selector uses
this bridge for substituted family leaves and indexed inner ranges. General recursive coverage
inside all compiler contexts remains open. `RecordContextLowering.lower` now threads the recursive
summary through program sequences and consumes it for conditional-frame compilation. Runtime
guards now recurse through this same dispatcher, including retained-loop producer/consumer
bodies. Exact history extensions weaken only new guard writes; disjointness checks preserve
untouched caller records. Parameter choices now also recurse through this dispatcher. Their
selected arm returns exact histories, while both arms reserve separate allocation bands; the
continuation restores imported records and allocates beyond both arm reservations. Embeddings
now recurse through the same record-context dispatcher. `correct_histories_context` and
`certifies_context` preserve a separate source context through loop entry, iteration and caller
return; target resource environments retain their own interpretation. Replay and emitted
decoding come from the same receipt. `RecordContextLoopLowering.lower` now generates a
retained outer loop whose body uses the recursive record dispatcher. Its `Result.certifies`
constructs replay, exact recursive histories and emitted decoding for all trip counts from
checked pitches, hygiene and the initial caller contracts. `RecordContextLoopReturn.correct`
now derives the complete caller core and exact active-port histories. `RecordContextProgram.lower`
installs this return in a sequence/range dispatcher; its `certifies_context` derives replay,
record tracking, resource floors, allocation readiness, exact port histories and emitted decoding.
The general `correct_histories_context` also derives predecessor record extensions. Actual fixture
27 consumes a nested-loop writer and imported magic port after the outer loop, with a proof
for all natural n. `RecursiveRecordCompiler.lower` now closes the arbitrary-nesting dispatcher
gap: both loop body passes recurse through this same walk, as do guards, parameter choices,
embeddings, sequences, and head-first loops. `RecordCompilerCertificate.Receipt.certifies_context`
derives replay, returned contexts and emitted decoding from its generated receipt. Fixtures 28
and 29 have uniform proofs and actual-artifact controls for nested returns and skipped/unselected
allocation joins. `RecordCompilerDescending.lower` now generates a checked descending body;
`RecordCompilerDescendingExecution.certifies` derives its reversed source replay, per-trip exact
record/port histories and final resource bounds, including zero trips.
`RecordCompilerDescendingReturn.correct` now constructs the complete caller context, exact
reversed record summary and active-port histories. `DescendingCounterSyntax.decoding` now
constructs the emitted ascending counter/singleton-source-binder derivation from a body receipt.
`RecordCompilerCounterExecution.histories` derives its descending source replay and intermediate
record histories; `CounterRecordSummary` substitutes the source iterator under the bound
counter when returning those histories. `RecordCompilerCounterLowering.lower` now generates
and checks the two-binder admission/resource obligations. `RecordCompilerCounterReturn.certificate`
constructs the returned receipt and the common dispatcher installs this descending branch.
`GeneratedDescendingDispatch` certifies actual fixtures 30, 31 and 32 for every natural n through
one common compiler call each. The original branch requires an empty source gadget environment;
the latest declared-family adapter removes that restriction for successful zero-fuel bodies.
The linked receipt interface and its sequence rule now have separate sufficient source/target
call depths and an exact target gadget table. `SourceCallBudget.generate` constructs source call
fuel from the actual declarations. Retained-call receipt construction/integration and admission
coverage remain M5 work. Uniform OCaml correspondence and whole-file quantum composition remain
open. M5–M8 are not complete. The final checkpoint records exact theorem and artifact scopes.

`CallBodyStateReturn.generate` now constructs the complete caller state after an accepted
callee body: simultaneous argument substitution, all four resource counters, origin-tagged
ports, the full reservation envelope, and returned recursive records. Its `Checked.certifies`
derives caller validity, resource floors and record tracking from the generated body histories.
`CallBodyContinuation.generate` resumes the common compiler from that constructed state;
`Result.certifies` composes source replay and final histories across the call boundary.
These are environment-indexed body adapters, with separate callee/continuation decoding
contexts. They do not yet construct the static retained-call linked receipt. The latest
checkpoint below records the actual CallReturn continuation and guarded-delivery controls.
`TargetReplayTransport.check_sound` and `replay` now bridge separately decoded target bodies
without assuming their syntax is identical. `GeneratedRetainedCallReplay` applies that bridge
to the actual retained wrapper/refresh suffix, carrying the compiler-generated returned state
and continuation histories for every i. This discharges an actual emitted-syntax example gate;
general uniform linkage admission and recursive call dispatcher/coverage remain open.

Current static call receipt status (2026-09-15): `SymbolicCallBody.generate` and
`SymbolicCallReturn.generate` now construct a single callee and returned state without freezing
any parameter environment. `DeclaredCallLink.receipt` constructs its retained-call receipt and
`DeclaredRecordCompilerCertificate.sequence` composes it with subsequent compilation. General
link acceptance remains a premise of that constructor. `GeneratedStaticCall.linked_declared`
discharges it for the actual parsed refresh gadget for every environment with the declared data
family, including arbitrary scalar/array bindings and prior allocation lists.
`GeneratedStaticReceipt.certifies` uses the resulting static receipt and parsed continuation
for every i and sufficient source/target fuel. It begins after the caller prefix and uses the
retained refresh call; it is not a new whole-file wrapper theorem. The existing wrapper-suffix
proof remains on its earlier adapter path.

Current retained-loop status (2026-09-15): declared-family receipts now compose through ascending
and head-first loops, guards and embeddings. Source/target call fuel and syntax budgets use exact
finite maxima across iterations. `GeneratedCallLoopReplay.certifies` constructs replay and complete
returned caller contexts for the actual CallLoop refresh loop, for every i and n and sufficient
fuel. The actual emitted call arguments and loop bounds are checked; the generic Lean loop packer
adds a trailing skip. General gadget linkage, recursive dispatcher integration and supported-form
coverage remain M5 gates. See the declared-loop checkpoint below for the exact scope and evidence.

The interface repair is substantive: `RetainedFamilyDomain.unrestricted_impossible` proves that
the old unrestricted linked receipt cannot represent even the actual retained call, because its
decoding field demands success with conflicting data-family assignments. The new declared-family
interface makes the file's family contract explicit; the old interface and its clients remain
unchanged. Remaining M5 work is general uniform linkage admission and recursive retained-call
integration/coverage, including calls inside control flow. The body generator still delegates
to the call-free recursive compiler. Neither M5 nor the production/whole-file milestones are
being marked complete by these new example proofs.

Supporting M5 relocation infrastructure: `ScopedPortRelocation` derives operand origins and relocated
parent demand from accepted scoped lookup and an allocation ledger. `ScopedSurgeryLowering`
constructs the corresponding measurement protocol and replay. `ScopedAllocationContext` now
maintains individual reservations through source preparation, scalar/family writes, entry and
placement; `ScopedAllocationSurgery` consumes that invariant directly. `ScopedLoopReturn`
summarizes loop reservations at the caller depth and restores safe sibling entry.
`ScopedLoopCorrect.correct` constructs joint semantic/allocation returns from accepted
positioned body lowering. `ScopedRecursiveContext.lower` now wraps the existing recursive
walk and automatically derives scoped export bounds, an allocation envelope and returned
record-family histories. Its supported forms are exactly those of that walk. `ProgramRelocation`
now moves complete retained QEC syntax across all four resource namespaces; `RelocatedSurgery`
and `RelocatedSurgerySyntax` validate the moved protocol and connect its replay to actual target
decoding. `ScopedLeafLowering` now refines the original leaf's operand lookup without changing
its acceptance boundary; `ScopedLeafEmission` uses the retained origins for exact resource
advancement. `ScopedSequenceLowering` threads these generated states through local sequences.
`ScopedRecordContext.generated` now constructs typed producer-origin histories from those
accepted sequences; `ScopedRecordWrites.measurement` derives their validity from actual moved
measurement updates. `ScopedConditional.lower` constructs origin-aware scalar selectors and
operands, source replay and exact target decoding. `ScopedSequenceRecords.lower` now threads
that context through local sequences and excludes legacy conditional leaves. Its `tracked`
induction constructs output record histories; `ScopedSequenceSyntax` derives complete moved
syntax decoding and sufficient-fuel stability. `ScopedCursorContext` and
`ScopedSequenceContext` now propagate active ports, record histories, reservation cursors and
source scopes through the accepted local sequence; `ScopedPreparationReplay` derives the
preparation matcher for its actual placed delivery. `ScopedSequenceReplay` now constructs
source replay and independent replay-producer acceptance for accepted local sequences;
`ScopedResourceWindows` and `ScopedResourceContext` derive their resource bounds and freshness.
All intermediate histories and emitted decoding come from the same lowering receipt. Local
code/axis/band conditions and initial context invariants remain explicit. `ScopedControlLowering`
now joins this path to nested runtime guards and embeddings, deriving both branch contexts,
caller placement restoration and exact moved syntax. `ScopedSparseReplay.certifies` constructs
independent canonical sparse replay acceptance, its returned contexts/resource floors and
sufficient-budget syntax decoding from the same accepted lowering receipt. This accounts for
unused logical allocation prefixes without changing the dense interface. `ScopedChoiceLowering`
now constructs parameter-arm entry/join and continuation contexts, and `ScopedChoiceSyntax`
connects their replay to exact retained-loop decoding, including synthetic-binder transport.
`ScopedRecursiveLowering.lower` now composes these constructions through recursively nested
choices, runtime guards and embeddings, with generated names and origin-tagged contexts.
`Lowered.certifies` derives independent sparse-producer acceptance, its actual returned
invariants and exact sufficient-budget syntax decoding from accepted recursive lowering.

The latest scoped-loop checkpoint adds family-backed conditional frames and runtime guards,
automatic lexical reader scopes, binder-safe transport of mixed record histories, and generated
iteration cursors for bodies that preserve imported exports. `FamilyBinderReentry.consumer_loop`
proves replay acceptance for the actual multiple-writer example's complete consumer loop at every
trip count. `actual_loop_decoding` connects the saved OCaml target loop to that same action tree.
The initial producer context is still an input. The following effect-based checkpoint extends
reentry to writing/preparing bodies: `ScopedEffectLoopIterations.histories` now derives all
iteration cursors from accepted body lowering and inferred effects. The latest record-return
checkpoint strengthens the common correctness induction with exact record-store extensions and
constructs the escaping loop family through `ScopedEffectLoopIterations.record_exports`.
The joint `context_exports` endpoint now derives exact record and active-port histories and a
fixed-size escaping port summary. `ScopedLoopReservation` retains the caller-depth reservation
envelope, and `ScopedLoopFamilyOrigins.returned` derives the origin-tagged family without double
relocation, with an explicit binder-independent offset condition. `ScopedLoopExitState.close`
now assembles the dependent return state and proves terminal resource/caller-environment
restoration. `ScopedEffectLoopIterations.exit_correct` derives its semantic and allocation
invariants from accepted loop-body replay. General loop/call dispatch, including next-scope
relocation admission, remains open. See the final checkpoint for the exact boundary.
`SymbolicFamilySelector.resolve` now constructs symbolic selectors for affine loop writers in
mixed scalar/family histories, with checked reader-range containment and origin-sensitive
semantic relocation. `SymbolicFamilyOrder.produce` handles multiple writers by checking actual
iteration-before-body priority, including overlapping rows with a provably dominant candidate.
Its results enter the same `Read.placed_lookup` endpoint and existing scoped record invariant.
The reader's lexical scope remains explicit until general loop dispatch generates it. General
loop/call dispatch, the remaining selector admission coverage and the uniform whole-file quantum
endpoint remain open in the common path. The older recursive wrapper remains for its consumers.

### M1 progress: signed non-CSS artifact, 2026-09-07

The executable code-declaration subtask now supports signed mixed-Pauli rows. The actual
`checked_general_code.qppm` five-qubit artifact also has a complete raw-file quantum theorem
in `GeneralCodeQuantum.raw_quantum_correct`: both files are independently read, their declared
code has checked rank/signs, and arbitrary logical inputs have equal decoded output branches,
source records and record-event weights under the ideal QEC semantics.

`ExactMatrixEncoder` checks Gaussian-integer amplitudes and proves complex isometry and Pauli
intertwiners. `ExactMatrixCompleteness` checks the full stabilizer projector, proving that the
encoder fills the declared codespace and reconstructs every supported operator. The five-qubit
encoder is generated from the actual declarations and checked for all logical X/Y/Z actions.
A kernel-checked control shows why phases matter: dropping its minus signs preserves
normalization but violates the declared stabilizers. The execution proof reuses the shared
transport behind the existing encoded-execution endpoint.

This closed the concrete non-CSS encoder-to-raw-file connection. At that checkpoint, the
reusable block algebra and production/merged-declaration boundary were still open.
This artifact has no magic delivery; M2–M6 retain their listed obligations.

### M1 progress: uniform block certificates and reachable signs, 2026-09-07

Completed proof obligations:

- `CertifiedCodeBlock.certify/fromSeeds` checks a data-only local rank witness and signed
  amplitudes against the declared code, complete projector and every canonical logical X/Y/Z.
  Accepted receipts derive rank, signs, complete encoding and logical actions. An encoder
  supplies dependency-sign evidence without enumerating all stabilizer subsets.
- `BlockEncoding` composes complete encoders and logical intertwiners through tensor products,
  encoded/unencoded spectators and bijective layouts. `BlockEncodingFamily` proves the port
  laws for every block count, including zero. `BlockEncodingDimension` proves the full common
  codespace has dimension `2^(k * count)`. No whole-program dense Gram check is performed.
- `PlacedBlockEncoding` proves that padding/permutation equals the actual ambient signed-Pauli
  interpreter, preserving all phases. Checked local Pauli laws therefore lift to arbitrary
  spectator code blocks and virtual-wire permutations without assumed ambient matrix equality.
- `ReachableMergeSigns` proves the actual ideal merge branch is fixed by its signed checks.
  A dependency with scalar phase other than +1 forces the branch to zero, including the
  extracted implementation. Controls cover redundant identity checks and the negative bare
  outcome made impossible by explicit plus-state preparation.
- The actual five-qubit declaration is accepted by the common seed-based producer. Swapping
  its logical X/Z labels remains a valid stabilizer declaration but fails the logical-action
  checker. Uniform code-family, addressed-layout and entangled-branch controls use that receipt.

At that checkpoint, two M1 deliverables remained; the lemmas above did not discharge either:

1. **Automatic witness search and coverage:** the local producer still receives classical
   seeds, normalization, binary rank data and layout bijections. Generate these from every
   in-scope declaration/layout, prove the search/producer covers the supported class, and
   connect the resulting witnesses to compilation. Acceptance soundness is already proved.
2. **Emitted merged-code certificate integration:** connect each actual emitted descriptor's
   binary support rank/logical count, dependence-vs-independence case and outcome signs to
   the same reachable execution. Existing abstract/placed rank theorems and the new ideal
   branch-sign theorem are ingredients; their coexistence is not this integration proof.

### M1 progress: automatic producers and merged-declaration integration, 2026-09-07

- `CodeRankSearch.search_complete` proves finite binary witness search succeeds exactly at
  the actual declared row-space rank, for every declaration. Its existence proof does not
  assume a supplied witness. `CodeBlockProducer` connects that search to local certification.
- `LayoutSearch.generate_complete` covers every bounded injective virtual placement and
  refuses aliases. Its generated permutation has the actual ambient signed-matrix semantics.
- `LogicalEncoderSearch.generate` now supplies seeds, normalization, signed amplitudes and
  rank data automatically. It projects onto the joint stabilizer/logical-Z positive eigenspace
  and applies the declared logical X operators. All candidates pass the complete certifier.
  A kernel counterexample proves plain stabilizer-projected seeds cannot encode a valid
  negative logical X, at any normalization or choice of seeds; the new generator handles it.
  The actual five-qubit declaration is also generated and certified without caller input.
  Its normalized generated matrix is proved equal to the encoder in the raw-file theorem.
- `MergedDeclarationRank` connects the actual full-width merged Pauli supports to the binary
  rank calculation, including the fresh X coordinate and zero Z coordinate. Dependent targets
  add one rank; independent targets add two. `MergedDeclarationSemantics` connects the same
  outcome-signed strings to the actual ideal branch and forces bad dependencies to zero.
- `CheckedMergedDeclaration.checked_program` combines descriptor membership, the addressed
  interpretation, merged rank/sign evidence and complete source/target instrument equality.
  `Evidence.placed_logical_count` supplies the printed sum(n)/sum(k) formula using checked
  distinct-parent rank and placement receipts, excluding unused spectators. The actual parsed
  five-qubit measurement prefix exercises this endpoint. These are ideal-surgery theorems;
  magic delivery and dynamic preparation remain in their original milestones.

### M1 progress: declaration-derived encoder laws, 2026-09-07

The following obligations are now proved for arbitrary declarations, without assuming an
encoding receipt, accepted candidate, supplied seed or normalization:

- `SignedCodespaceExistence.signed_consistent_iff` proves that checked signed stabilizers
  have a nonzero common fixed vector exactly when their dependency signs are consistent.
  The trace expansion retains every redundant check and all signed multiplication phases.
- `LogicalProjectorExistence.zero_column_exists` proves the generator's joint
  stabilizer/logical-Z projector has a nonzero computational seed. Conjugation by the
  declared logical Xs proves that adding logical Zs preserves the stabilizer projector's
  nonzero trace. No additional full-rank or joint-consistency premise is assumed.
- `LogicalEncoderCandidate` proves positive computed normalization for nonzero seeds and
  every candidate's exact stabilizer equation. `LogicalEncoderOrbit` and `LogicalEncoderGram`
  prove the full Gaussian-integer Gram equation: equal computed norms and pairwise orthogonality.
  Distinct logical labels are separated by their declared logical-Z eigenvalues.
- `CanonicalLogicalAction` identifies the certifier's canonical operators with existing
  little-endian bit semantics. `LogicalEncoderActions.candidate_logical_check` proves that
  **every** generated candidate passes the existing X/Y/Z action checker, preserving the
  signed logical representatives, bit numbering and the full imaginary Y phase.
- `LogicalEncoderCoverage.generate_complete_of_full_projector` composes all of these laws
  with generated binary rank data and the actual `LogicalEncoderSearch.generate` function.
  Its only additional hypothesis is explicitly named `FullProjector`.

### M1 completion: binary rank to the full quantum projector, 2026-09-07

The last obligation is now discharged:

- `PauliBinaryDual.commutes_iff` turns the actual binary witness duals into physical Pauli
  operators with exactly the required commutation table, including mixed X/Y/Z rows.
- `CodeBasisDimension.basis_dimension` computes the normalized basis-projector trace and
  uses the projection trace/dimension theorem to prove its codespace has dimension `2^k`.
- `EncoderCompletenessFromRank.fills` proves that a stabilized isometry of that dimension
  fills the entire declared codespace. `exact_complete` derives the full existing checker
  equation `2^m * A A† = normSquared * product(I + stabilizer)`, retaining all redundant rows.
- `LogicalEncoderComplete.full_projector` applies this result to every positive generated
  seed. `generate_complete` discharges the conditional producer theorem, and `generate_iff`
  proves both completeness and refusal outside the stated declaration conditions.

This closes M1 together with the rank/layout searches, uniform block/port/spectator semantics,
actual signed merged-declaration integration, and raw five-qubit connection listed above.
The underfilled regression still distinguishes an isometry from a complete encoder, and now
the universal converse also proves that the generator refuses that declaration.

The searches are finite reference producers, with no large-code performance claim. They have
not replaced the ordinary OCaml production path; its all-artifact certification connection
and implementation refinement retain their M6/M8 obligations. M1 coverage has not been
restricted to declarations that already have a supplied encoder certificate.

The original milestone criteria follow. M2 was subsequently closed by the common quantum
producer described below; M3–M8 retain their original obligations.

| ID | Deliverable | Completion criterion |
| --- | --- | --- |
| M1 — complete | General code and layout evidence | Universal rank/layout and signed-encoder coverage; full quantum projector derived from actual binary rank; uniform block/port/spectator semantics; merged rank/sign/execution integration and raw non-CSS artifact connection. Final endpoint: `LogicalEncoderComplete.generate_iff`. |
| M2 — complete | Automatic dynamic execution certificates | A common producer and soundness theorem handle supported preparation, overwrite, nested runtime guards, and sequences. They construct reservation, active-port, latest-record, input/output and probability evidence without per-example custom model proofs. Existing flat guard refusal is replaced only where these obligations are discharged. Endpoints: `DynamicFileQuantum.Certificate.correct`, `DynamicFileProbability.normalized`, `DynamicFileCoverage.complete`. |
| M3 — complete | Complete injection integration | Connect the existing T/Tdag algebra to the canonical source/external-record semantics and the actual emitted complete surgery/correction programs. Cover every emitted T/Y/CCZ delivery variant and supported injection capsule, including both guard outcomes, signs, readouts, discarded helpers and spectators. No assumed component channel equalities remain in the final endpoint. |
| M4 — complete | Symbolic rotation preservation | Source rotation and target ppmrot have connected axis, sign, angle, logical-index and commutation semantics, for all admissible symbolic values. The complete checker handles this primitive. Retaining it as an exact abstract operation is sufficient here; finite gate synthesis is a later contract, with an explicit error bound if approximate. |
| M5 | Uniform parametric composition | Prove the theorem for every admissible parameter valuation and supported gadget argument/placement, rather than one witness and an enumerated loop. Cover loop order, empty/nested loops, call rebasing, resource freshness, record scope and allocation joins. Explicit well-formedness/preconditions justify bounds and commutation; sufficient interpreter fuel cannot change the result. |
| M6 | Production certification and one public theorem | Cover every in-scope source/target grammar form with independent raw-file interpretation; generate and check certificates through the ordinary OCaml command. A successful certified result includes a kernel-checked proof about those exact bytes. Expose one canonical end-to-end theorem composing M1–M5. Keep certificate soundness, producer coverage/completeness, and unsupported-form refusals distinct. |
| M7 | Finite acceptance and cleanup | Freeze a feature/obligation matrix. Every supported row has a theorem and generated regression; every excluded row has an explicit documented diagnostic. Regenerate the current examples and certify their in-scope semantics, recording rather than hiding remaining parameter obligations. Run targeted clean builds and meaningful negative mutations; consolidate public APIs, remove proven-unused legacy paths and document the remaining service assumptions. Stop adding unrelated examples once this matrix passes. |

M1 and M2 supply the reusable basis for M3. M4 can be developed independently. M5 lifts the
local and dynamic results; M6 assembles the production endpoint; M7 closes the fixed acceptance
matrix. Additional examples should discharge a named obligation or guard against a concrete bug.

### M2 first increment: generated branch cursors, 2026-09-07

`DynamicPreparationMatch.certifyAll` now generates structural matching evidence for preparation,
overwrite, ordinary atoms, nested retained guards and sequences. It checks every possible incoming
cursor using the existing independent atom matcher. Guard joins retain taken and skipped active
bindings and newest record writers separately; `Derivation.reserved` proves that all resulting
cursors end at the same exact static reservation boundary. Complete target consumption is checked.

`DynamicPreparationSimulation.certified_correct` composes these generated joins through the
existing hierarchical target execution and branch-dependent observation. Its `LocalLaws` premise
contains only atom pairs in the generated certificate. No caller-supplied guard or sequence
invariant is required. Local quantum compatibility is still a premise, not an automatically
produced proof. Possible cursor lists conservatively include both guard outcomes and may grow
exponentially; path feasibility is not inferred from equal selectors.

Outstanding at the first increment (superseded by the next progress entry):

1. Generate the tracked cursor updates and local preparation/measurement/frame quantum
   certificates from checked block/layout data, replacing the example-specific local models.
2. Generate initial encoding, branch-dependent output observation, trace/probability and validity
   evidence for those same dynamic layouts, including overwrite with entangled spectators.
3. Assemble the common complete-file producer, prove its supported-form coverage, and replace
   compound-guard refusals only for the forms whose complete obligations are discharged.

### M2 second increment: generated execution and signed quantum constructors, 2026-09-07

The following obligations are now discharged:

- `DynamicReplay` computes actual source-aware cursor updates and executes the checked plan.
  Erasing its bookkeeping gives the independently interpreted target execution, unconditionally.
  Runtime branches retain their own active ports and latest writers while reserving the whole
  guarded allocation band. `DynamicReplayProducer.certifyAll_complete` proves coverage against
  independent syntactic matching plans from nonempty initial cursor lists, not accepted receipts.
- `DynamicReplaySimulation.certified_correct` uses that generated execution. The former supplied
  tracker and erasure equation are gone; local quantum simulation remains an explicit premise.
- `SignedDelivery` constructs T/Y/CCZ states using M1's general complex signed encoder. The old
  unsigned orbit encoder is not a prerequisite. `SignedPlacedDelivery` adds generated arbitrary
  injective virtual wire selections, with exact selected-bit, isometry and trace laws.
- `EncodedActiveReset` derives reset/rebinding on the full checked codespace, allowing arbitrary
  old-storage/spectator entanglement. A kernel counterexample refutes unrestricted decoding/reset
  naturality on an input outside a proper code. The reachable-codespace premise is essential.
- `EncodedResourceReset`, `SignedResourceObservation`, and `SignedCCZObservation` handle unused
  logical slots for arbitrary positive code.k. Old unused slots are traced out; fresh unused
  slots are explicitly initialized to zero. The T/Y and joint entangled CCZ ket equations are
  connected to the actual signed delivery encoders, without assuming a supplied channel equality.
- `BlockObservation` constructs initial encoding and output Kraus operators from complete block
  evidence. Recovery, codespace, isometry, logical-action and trace equations are proved uniformly.
  `LogicalSubsystem` generates the active/hidden split for every bounded injective logical-wire
  selection and proves the actual selected-bit order. No example supplies these quantum diagrams.
- `DynamicFileStructure` now checks actual complete retained-guard files. Its new `DynamicFileScope`
  shares `ValidationTraversal.validateHeader` with the old validator, then audits source data bounds
  and all reserved physical/logical/record/syndrome bands. The virtual inventory is checked globally.
  Whole-file structural coverage follows from declaration coverage, replay matching and finite checks.
  The old semantic endpoints still refuse compound guards; structural success is not quantum success.

**M2 is still open.** Its remaining work is now the following fixed integration chain:

1. Construct each cursor's logical-wire selection from the actual block inventory and newest port
   bindings, and connect the full composed physical encoder and signed services to those same
   addressed operators/emitted bands. Handle initial preparation and all modeled input/output
   slots explicitly; an unresolved source port cannot silently choose a physical wire.
2. Use those generated layouts and the proved reset/measurement/frame equations to produce
   `DynamicReplaySimulation.LocalLaws` for the canonical source model. No per-example local model,
   supplied observation equation, or assumed action compatibility may remain in the public result.
3. Assemble initial recovery, reachable codespace, branch observation, positivity and event-weight
   evidence into the common semantic file producer; prove its supported-form coverage. Close M2
   only when the complete guarded artifacts use it without the old custom local models. Replace
   semantic guard refusals only then. M3 injection and M4 symbolic rotation retain their own scope.

The example regressions cover generated branch replay, exact nondefault source destinations,
latest records, nested reservations, complete-file bounds/aliases, improper-code reset failure,
arbitrary selected logical bits, empty active subsystems and placed joint CCZ delivery. The layout
search coverage theorems are used directly: kernel reduction of the search's function ordering is
not assumed. These are finite reference producers, not a production scalability claim.

Validation: the 3,876-job combined Lean build passed with all 118 new proof gates accepted.
All 24 positive compiler examples remain byte-identical, five deliberate negative fixtures
were preserved, and the seven raw artifact pairs are current. These successful checks validate
the increment; they do not discharge the remaining M2 integration premises listed above.

### M2 third increment: inventory registers and sparse source ports, 2026-09-07

The register/address integration now has concrete constructors and proofs:

- `BlockRegister.index_bit` identifies every repeated block's flat little-endian wire.
  `BlockRegisterOperators` identifies its tensor operators with the existing signed-Pauli
  interpreter and derives each declared logical X/Y/Z action at the exact flat logical slot.
- `InventoryPhysicalLayout` generates the whole virtual permutation from the actual checked
  block inventory, including all block wires and extra ambient spectators. Its full encoder
  is complete. `InventoryLogicalLayout` resolves current source bindings into these ordered
  block coordinates, refusing invalid blocks, invalid logical slots and aliases.
- `InventoryRegister` combines those generated layouts and M1 code evidence to construct
  initial encoding and branch observation. Initial recovery, constructed-check codespace,
  and trace preservation are derived; no caller supplies the full matrix or subsystem split.
- `AddressedTensorTransport` identifies padding/permutation of an already addressed signed
  operator with direct interpretation at its new addresses. `InventoryRegisterActions`
  uses this to connect declared logical actions and every signed stabilizer to the same
  generated full encoder. `InventoryRegisterChecks.reconstruct` derives reconstruction from
  the actual interpreter's `GlobalSpace`, through the proven inclusion of generated checks
  in the interpreted parent checks. This connection no longer needs an example's hypothesis.
  `LogicalSubsystemActions` derives each selected-axis Kraus observation equation from that
  full encoder action and the generated active/hidden split.
- `PartialLogicalLayout` and `CursorLogicalLayout` distinguish genuinely unbound source
  ancillas from invalid bound ports. Sparse source names need storage only for their active
  support. `PartialLogicalObservation` supplies explicit zero insertion for unbound source
  scratch slots, with support-input recovery and trace preservation. It does not recover
  arbitrary independent states in absent storage slots. The public file theorem must connect
  this initialization contract to declared source inputs before using this observation.

**M2 remains open under the same three integration criteria above.** In particular, the
generated constructors have not yet replaced `DynamicReplaySimulation.LocalLaws`. Remaining
work includes deriving action/reset/rebinding laws for the same branch observations and assembling the
complete-file input/output/positivity/event-weight theorem with coverage. The semantic guard
refusals remain in place until that theorem is available. No additional milestone is closed
by these component results.

Fresh OCaml corpus comparison again produced 24 byte-identical positive QEC artifacts and
preserved all five deliberate negative fixtures. All seven raw source/target artifact pairs
and their AST export are current. New controls exercise reordered inventory blocks, a nonzero
logical slot, arbitrary physical placement and spectators, missing/aliased ports, and source
ancillas 0 and 9 with eight unbound holes. The combined 3,853-job Lean build passed with all
97 new proof gates accepted. The new Lean files have no proof placeholders or trust escapes.
The detailed gate audit is in `compiler/_scratch/m2-inventory-audit.json`; the build log is
`compiler/_scratch/m2-inventory-build-final.log`. These validate this increment, not M2 closure.

### M2 fourth increment: canonical cursor actions and emitted delivery, 2026-09-08

The same three M2 exit criteria still apply. The ordinary-action part now has a generated
local replay theorem rather than an example's quantum compatibility premise:

- `CursorRegister` connects sparse source bindings to the full physically placed inventory.
  Its initial state belongs to the actual interpreter's signed `GlobalSpace`; recovery,
  trace and positivity are derived. Extra physical spectators do not enlarge source support.
- `PartialLogicalActions` proves that zero insertion and decoding commute with actions at
  bound slots. `CursorRegisterActions` identifies all X/Y/Z operations with the actual
  resolved physical port, including nonzero local logical indices.
- `CursorSourceFactors` connects independent source interpretation and target grounding.
  `CursorSourceActions` derives both sides of the whole ordered Pauli-product equation.
  `CursorOrdinarySemantics` uses it with the existing checked surgery semantics to obtain
  the canonical measurement/frame/conditional-frame execution and codespace laws.
- `CursorObservationFamily` generates observations from active addressing only, with
  constructor coverage from valid cursor receipts. Reservation counters and record maps
  cannot change quantum observation. Its failed-layout fallback is never treated as an
  accepted cursor: every use of its exactness/trace/recovery theorem requires a valid receipt.
- `CursorOrdinaryReplay.correct` supplies the ordinary local replay law using that generated
  observation and the canonical source algebra. Its inputs are code evidence, the actual
  cursor layout, finite source bounds, syntactic matching and the quantum support check.
  No user-supplied observation equation or local quantum model remains in this theorem.
- `EmittedSignedDelivery` generates the signed service carrier directly from the emitted
  allocation band and its checked physical placement. Its bit-selection theorem identifies
  every actual resource wire; its encoder is exactly the signed M1-derived resource encoder.
  Isometry, trace and positivity follow for T/Y and joint CCZ resources.
- The reset review identified why logical-port injectivity alone is insufficient for a
  general high-rate block: its resource preparation also resets its other logical slots.
  `CursorPreparationIsolation` checks that every unaffected active source port lies outside
  the entire prepared block band. `PreparationIsolationControls` uses a checked two-logical-
  qubit identity code to exhibit distinct before/after layouts that fail this stronger check.
  This is a missing premise of the generic reset construction, not evidence that an emitted
  compiler artifact has this collision. The common producer must discharge this finite check
  from reachable allocation invariants when assembling the reset law. `CursorFreshness` now
  proves the invariant from empty initial ancilla bindings and distinct data/resource families:
  every active ancilla is at logical slot zero in an already reserved block. Binding, skipped
  reservations, matched atoms and complete replay plans preserve it, and it implies the
  whole-block isolation check for the next preparation.

**M2 is not closed.** The remaining central local case is preparation/reset/rebinding for
these same generated inventory observations and emitted signed service carriers, including
newly bound sparse slots, partial overwrites and hidden logical slots of high-rate codes.
The ordinary theorem does not prove that case. After it, the generated leaf laws must be
assembled for every reachable cursor, the zero-initialized scratch contract connected to
declared source inputs, and the complete-file recovery/codespace/positivity/event-weight and
coverage theorem installed in the guarded artifact path. Existing semantic refusals remain
until that integration succeeds. The source/target checks above are finite syntactic and
code checks, not assumed semantic equalities.

The fresh OCaml regression run again reported 24 byte-identical positive artifacts, preserved
all five deliberate negative fixtures, and verified all seven raw source/target artifact
pairs and their actual AST export. New Lean controls cover sparse `anc[9]`, a reservation
counter of 77 with independently active ports, a two-factor Y/Z frame, and a joint CCZ band
on noncontiguous physical wires `[3, 1, 0]`. The combined build log for this increment is
`compiler/_scratch/m2-cursor-build.log` passed all 3,879 jobs. The final expanded regression log is
`compiler/_scratch/m2-cursor-build-final.log`: all 3,882 jobs passed. The scoped audit
`compiler/_scratch/m2-cursor-audit.json` found all 93 expected proof gates accepted, no missing
gates, no overlong lines and no trailing whitespace. This count includes retained gates in
the two extended partial-layout modules. Acceptance remains separate from milestone closure.

### M2 fifth increment: regrouping and quantum reset, 2026-09-08

`BlockFamilyPermutation` proves that the repeated signed encoder is covariant under the same
physical/logical block permutation, and factors into resource/rest encoders after a generated
regrouping. `InventoryResourceSelection` obtains those resource block indices from the emitted
band, including when their order differs from the inventory order. The new CCZ control selects
inventory indices `[2, 0, 3]` and checks the encoder factorization with that generated permutation.

`EncodedBlockReset` proves reset compatibility with an independently encoded rest register,
including arbitrary joint input matrices and changes of virtual basis. `ResourceRebinding`
handles a fresh resource with unused logical slots: it traces out the old source ports and the
fresh unused slots and obtains the source reset. These are the quantum components needed for
the remaining preparation case, with explicit preparation of the new hidden slots.

The regrouping/reset basis build passed all 3,858 jobs in
`compiler/_scratch/m2-reset-basis-build.log`. The integrated reset build passed all 3,886 jobs
in `compiler/_scratch/m2-reset-integration-build.log`; `compiler/_scratch/m2-reset-audit.json`
records all 125 scoped proof gates accepted, with no missing gates or line-format violations.
The same M2 boundary remains: these reset charts
must be identified with the actual generated cursor observations and emitted carrier partition,
then used in the generated preparation local replay law and the common file endpoint. The
generic reset theorem does not itself establish that coordinate identification or file coverage.

### M2 sixth increment: actual inventory service charts, 2026-09-08

`InventoryBlockChart` now identifies the existing full inventory encoder with its recursive
block tensor and ambient spectators, and proves the exact placed bit of each block wire.
`InventoryResourceChart` and `InventoryResourceBits` isolate the emitted resource band using
the generated inventory permutation. Their factorization and reset equations are proved from
that construction, including noncontiguous wires and reordered block declarations.

`SignedResourceChart` identifies the resource tensor's zero-hidden-slot columns with the signed
T/Y or joint CCZ encoder. `InventorySignedDelivery` combines that chart with the complete
inventory: it constructs a carrier whose selected bits are exactly the emitted band, proves
reset through the full encoder for arbitrary joint logical operators, and proves preservation
of the actual declared signed code space, trace and positivity. Its carrier uses the complete
inventory's spectator chart; installing it in the common semantic producer remains required.
The earlier band-only constructor does not substitute for that integration.

The integrated service build passed 3,850 jobs in
`compiler/_scratch/m2-inventory-signed-build.log`. The new
`InventoryResourceChartControls` regression build passed 3,874 jobs in
`compiler/_scratch/m2-chart-controls-build.log`: a checked two-logical-qubit code, CCZ wires
`[6, 7, 2, 3, 0, 1]`, a reordered four-block inventory and an extra ambient bit. It also checks
that a data/resource alias fails the whole-inventory layout check and that a nonzero unused
logical slot has zero prepared amplitude.

`PartialLogicalReduction` separates the signed decoder from the partial logical observation
and proves its exact matrix entries, including zero outside the initialized source support.
`CursorDeliveryReduction.supported` now reduces the actual inventory-aware signed delivery
followed by any accepted cursor observation to that logical operation, for every input in
the declared code space. The combined regression build passed all 3,897 jobs in
`compiler/_scratch/m2-chart-integration-build.log`. The exact-name audit
`compiler/_scratch/m2-chart-audit.json` accepted all 171 scoped proof gates with no missing
gates, overlong lines or trailing whitespace. This includes retained gates from earlier
increments, not 171 new theorems in the sixth increment.

**M2 remains open.** The physical signed-delivery/full-encoder connection is now proved for
this generated inventory-aware carrier. The next boundary is the finite logical rebinding
identity for the generated before/after cursor observations, including sparse unbound source
slots. That identity must yield the canonical source preparation local replay law, followed
by reachable-cursor construction, declared-input recovery and the common complete-file
codespace/positivity/event-weight/coverage endpoint. Guarded semantic refusals remain in place.

### M2 seventh increment: sparse slots and spectator independence, 2026-09-08

`PartialLogicalShadow` completes partial source selections using separate mathematical shadow
slots. It proves injectivity, preservation of bound coordinates, disjointness from fresh
resource coordinates, and exact source bits after zero initialization. These slots are proof
coordinates; this construction does not add QEC allocations or establish the quantum
observation identity on its own.

`LogicalSubsystemComplement` proves that a wire permutation fixing all selected source wires
acts only on their complement. `LogicalSubsystemObservation` then proves equal partial-trace
observations for any two completions of the same selection, including arbitrary joint input
operators. The new controls deliberately change the spectator permutation and exercise a
sparse ten-slot source with only slots 0 and 9 bound.

The combined build `compiler/_scratch/m2-shadow-integration-build.log` passed all 3,901 jobs.
The exact-name audit `compiler/_scratch/m2-shadow-audit.json` found all 199 scoped gates
accepted and no line-format violations. The source rebinding, preparation replay and common
file endpoint listed above remain required for M2 closure.

### M2 eighth increment: exact sparse quantum observation, 2026-09-08

`PartialLogicalSwap` constructs the explicit involution exchanging bound source shadows with
their storage wires. `PartialLogicalSwapBits` and `PartialLogicalIndexBits` prove its exact
selected/unselected bit behavior in the generated source and storage layouts.
`PartialLogicalCross.index` identifies the resulting crossed-coordinate chart.
`PartialLogicalShadowObservation.correct` then proves, for every joint input operator, that
observing a zero-shadow extension gives exactly `PartialLogicalReduction.run`. This closes
the quantum representation of sparse source holes; it is stronger than a classical bit test.
The sparse ten-source-slot regression now includes that arbitrary-matrix observation identity.

The combined build `compiler/_scratch/m2-shadow-observation-integration-build.log` passed
3,906 jobs; `compiler/_scratch/m2-shadow-observation-audit.json` records all 225 scoped gates
accepted, without missing gates or line-format violations.

The remaining preparation law must apply the totalized source selection and fresh resource
selection in a common register decomposition, then identify the new source bindings with the
canonical source reset. This includes matching CCZ tensor bit order with source destination
order. The zero-shadow theorem is not itself that rebinding/reset law. Reachable-cursor
construction and the complete-file endpoint above remain necessary; M2 is still open.

### M2 ninth increment: reachable cursors and exact resource order, 2026-09-08

`DisjointLogicalSelection` and `CursorResourceSelection` generate a common decomposition
containing the old totalized source and every logical slot of the actual fresh resource band.
The exact source/resource wire laws follow from cursor freshness and the emitted-band check.
The 19-wire control proves its coordinates symbolically; it does not evaluate the exhaustive
reference permutation search. Its checked resource order is `[4, 5, 0, 1, 6, 7]`.

`PartialLogicalRebind` and `CursorRebinding` construct the post-preparation partial layout
directly from `Ports.bind`. They prove injectivity, preservation outside the destination,
and exact replacement by logical slot zero of each new block. The shadow selections before
and after binding are identified with the source/resource wires of the common decomposition.
These are coordinate identities, not yet the quantum rebinding equation.

`CursorReachability.file` now obtains available cursor layouts before and after every replay
leaf, and on both guard outcomes, from the structural file's actual action checks and an
available initial cursor. This closes the reachable-cursor construction subtask. It does not
assume an independently supplied receipt for every branch, and skipped bands do not activate
new source ports. Initial declared-input recovery and semantic local laws remain separate.

`MagicStatePermutation` proves invariance of the named T/Y/CCZ kets under port permutations.
`SignedResourceOrder.read_logical` identifies the actual signed resource chart with source
little-endian order: CCZ reverses its three tensor bits, and `named_ket` proves equality of
the resulting joint state. This includes arbitrary unused logical-slot values in the chart;
the delivered state still explicitly initializes those unused slots to zero.

`LogicalSubsystemReset` proves spectator-completion independence. `SpectatorReset` proves
reset commutes with adjoining spectator operators, and `CursorShadowDelivery.supported`
applies it to the actual physical signed delivery and zero-shadow observation. The extension
of `ResourceRebinding` also traces remaining unobserved spectators in its quantum reset law.

New controls cover T preparation into sparse `anc[9]`, Y overwriting that same destination,
unchanged data and holes, skipped reservation, joint CCZ block order, and changed spectator
completions. The OCaml corpus recheck again found all 24 positive artifacts byte-identical
and preserved all five negative controls. All seven raw source/target pairs and the actual
AST export are current (`m2-rebinding-corpus.log`, `m2-rebinding-artifacts.log`).
The combined build `compiler/_scratch/m2-rebinding-integration-build.log` passed 3,920 jobs.
The final build `compiler/_scratch/m2-rebinding-integration-final.log` also passed 3,920 jobs.
The exact-name audit `compiler/_scratch/m2-rebinding-audit.json` records all 296 scoped gates
accepted, with no missing gates, overlong lines or trailing whitespace. This includes retained
gates from earlier increments. The review-script parser and scoped diff whitespace check passed.

**M2 remains open.** Its remaining work is:

1. Apply the common-decomposition coordinate identities to the quantum before/after
   observations, identifying their partial traces with `ResourceRebinding.observed_reset`
   and the independently defined `CanonicalPreparation.partition`.
2. Use that equation and the inventory-aware signed service to generate the canonical
   preparation local replay law. Ordinary local replay and cursor availability are proved.
3. Connect declared source inputs and explicit zero scratch to initial recovery, then assemble
   the complete-file codespace, positivity, branch/event-weight and coverage endpoint and
   install it in the guarded artifact path. Existing semantic refusals remain until this passes.

These are the remaining parts of the original M2 criteria, not additional milestones or
replacements for the intended theorem. Proof-gate totals remain regression evidence only.

### M2 tenth increment: quantum observation in the common decomposition, 2026-09-08

`WireObservationChart` proves that equal selected bits and spectator bits independent of the
source value determine the same quantum partial trace. The proof constructs the bijection
between the hidden coordinates; it does not assume a quantum observation equation.
`PartialLogicalObservationChart` proves those bit laws for the existing sparse cursor chart,
then transports its exact zero-shadow observation theorem to any such checked decomposition.

`DisjointLogicalChart` constructs the joint source/resource basis from the actual disjoint
selections, proving the selected source bits, selected resource bits, and untouched spectator
bits. `CursorResourceObservation.quantum_before` uses it to identify the pre-preparation
cursor observation with the partial trace in the actual common source/resource decomposition,
for arbitrary joint logical operators.

This closes the before-observation side of the remaining rebinding diagram. The after side
still needs its coordinate construction, retaining the newly prepared ports while tracing
the old destination and unused slots. Applying the generic quantum reset law, connecting the
canonical source partition, and the remaining M2 integration above are still required.

### M2 eleventh increment: canonical preparation quantum equation, 2026-09-08

`CursorPreparationQuantum.supported` now proves that the actual inventory-aware signed
delivery, observed through the generated rebound cursor, equals the independently defined
`CanonicalPreparation.partition` reset on the original source observation. It applies to
every operator in the declared global codespace, including arbitrary entanglement with old
destinations and other spectators. It requires checked physical placement, a certified signed
code, the actual checked delivery band, source bounds, and the syntactic cursor freshness law;
it does not accept a caller-supplied quantum compatibility equation.

The proof connects both actual cursor observations to `DisjointRebindingQuantum.reset_packed`.
`CanonicalPreparationChart` verifies the native source partition's bits, while
`SignedResourcePortChart.prepared_index` proves the named joint state agrees with the exact
source-facing resource order. `InventoryServiceReset.reset_chart` connects that resource reset
to the actual signed service and its zero-shadow extension. `InventoryDeliveryModel` generates
the checked inventory service used by replay. These dependencies pass their clean proof gates.
The preparation quantum endpoint's three gates passed in
`compiler/_scratch/m2-preparation-replay-build.log`; that log's replay consumer was still under
development at this checkpoint, so it is not a completed integrated-build claim.

This supersedes the open before/after quantum decomposition and local quantum equation listed
in the ninth and tenth increments. **M2 remains open:** install the canonical preparation
local replay law, complete declared-input/zero-scratch initialization, and assemble and test
the complete-file probability, coverage, and guarded-artifact endpoint. Those original exit
criteria are unchanged.

### M2 completion: generated complete quantum execution, 2026-09-08

The three integration requirements retained throughout the M2 checkpoints are now discharged:

1. `CursorPreparationQuantum.supported` connects the actual emitted signed service and its
   full-resource reset to the canonical source preparation through the generated before/after
   observations. `CursorPreparationReplay.correct` and `CursorReplayLocals.plan` generate every
   local law from finite checks and reachable cursor freshness. No caller supplies `LocalLaws`,
   a delivery matrix, an observation diagram, or an assumed component channel equality.
2. `CursorDeclaredInput` derives an isometric physical encoder from the file's declared input
   interval and the actual signed inventory. Its canonical source input has explicit zero
   scratch and padding. `CursorFileExecution.correct` combines target erasure, exact canonical
   source execution, branch-specific output observations, reachable codespace/ports, newest
   record writers and all record-event weights. `InventoryExecutionProperties` proves actual
   physical branch positivity and total trace, including skipped guards and joint delivery.
3. `DynamicFileQuantum.certify` assembles these into a common complete-file certificate.
   `Certificate.correct` is its quantum soundness theorem. `DynamicFileProbability.normalized`
   proves positive observed branches, total mass one, and every event probability in `[0,1]`.
   `DynamicFileCoverage.complete` derives producer success from independent structural matching,
   M1's signed declaration/rank conditions and finite bounds/address checks, without an accepted
   structural certificate or a supplied encoder. It composes the existing structural producer's
   coverage with the new quantum stage, rather than assuming their semantic compatibility.

`DynamicGuardedArtifact.raw_correct` and `.normalized` use the independently read, actual
guarded-overwrite files with this producer. Only finite dimensions, placement and inventory are
supplied. `DynamicQuantumControls.source_execution` checks the actual exported guarded-preparation
program with arbitrary declared data input and an unconditional continuation after the guard.
Its nested-guard control uses the same common theorem. Missing inner guards, aliased physical
storage and insufficient source capacity are rejected. The new modules are in the public imports
and repeatable example-review script; the raw artifact endpoint is checked directly after reading
the bytes. The earlier custom-model examples remain separate regression lemmas, not dependencies
of the common guarded-overwrite quantum proof.

The public boundary is explicit: source scratch is initially unallocated, data and fresh-resource
families are distinct, and supplied finite `dataCapacity`/`sourceWidth` bounds include every modeled
source port, including sparse source names. Those dimensions are checked, not inferred by counting
reserved blocks. Arbitrary quantum data inputs occupy the declared interval; padding and initially
unbound scratch are zero. Preparation handles arbitrary reachable old-storage/spectator correlations
and unused logical slots of any positive `code.k`, using the actual general signed code certificate.
The supported leaves are canonical measurement, Pauli frames and T/Y/joint-CCZ preparation, composed
by sequences and nested runtime guards. Expansion uses the specified parameter environment and fuel.
Invalid source leaves, layouts, bounds or unmatched branches are refused. This new hierarchical
semantic path accepts the supported compound guards; older flat-only entry points keep their own
scope and are not silently used as guarded proofs.

The finite reference searches and conservative enumeration of possible cursors have no scalability
claim. M2 does not close injection-capsule integration (M3), symbolic rotation (M4), uniform
parameter/fuel independence (M5), ordinary CLI/raw-grammar certification coverage (M6), the complete
acceptance/legacy cleanup matrix (M7), or OCaml implementation refinement (M8).

Validation passed: 3,950 combined Lake jobs; all 397 expected proof gates across 76 scoped
files accepted; no proof escapes or formatting violations. The direct raw reader/endpoint
recheck passed all 14 gates. All 24 positive corpus artifacts remain byte-identical, all five
deliberate negative controls were preserved, and all seven raw artifact pairs are current.
Validation logs and the exact proof-gate audit are recorded in `REVIEW_HANDOFF.md`.

### M3 first integration: complete emitted files and external records, 2026-09-08

`FullInjectionCertificate.generated` proves that the common quantum producer accepts the actual
complete Surface9 T and Tdag exports. M1's declaration coverage constructs the encoder without
enumerating a whole 45/54-qubit matrix. `source_capsule` identifies the exported source with the
existing Lean `injectTRot` syntax for each sign. `source_execution`, `target_execution`, and
`probabilities` connect the actual complete surgery/correction programs to canonical QPPM quantum
branches, all source records and normalized probabilities. All three declared data inputs remain
arbitrary, including spectators. The conditional Y and Tdag's later unconditional reserved band
are present in this proof; it is not a prefix-only certificate.

`FullResourceCertificate` also certifies the actual exported T, Y and joint CCZ delivery programs,
including their sparse source destinations and subsequent measurements. The current OCaml export
of all 28 original ASTs and 34 target mutations is byte-identical to `AllFixtures.lean`; its ten
parser/compiler/export refusal controls passed. These are exported-AST quantum theorems, not new
raw-parser coverage claims.

`ExternalInjectionBranches` relates the actual two-measurement external-record instrument to the
existing corrected T operator identity. It proves the four branch records and exact weighted
density equation, and proves why one reused record slot cannot retain both outcomes. The local
`t_branch_quantum` helper still has the explicitly stated preparation invariant and Pauli algebra
premises; these must be derived at the actual canonical source sites before the final capsule
theorem can use it. `NamedInjectionPreparation` proves exact equality, including phase and
normalization, of the actual named T/Y service kets with the older preparation columns and obtains
their local invariants.

**M3 remains open.** Its remaining integration is finite and specific:

1. Prove the global index/axis and reset connection between canonical source operations and the
   older circuit algebra. Their wire numbering conventions differ; direct identification is
   invalid, as proved by `InjectionIndexControls.unconverted_index_is_wrong`. Lift the named
   preparation-column equations through the actual source partition,
   including arbitrary old-port/spectator entanglement and every reset Kraus term.
2. Connect the actual external-record quarter capsule, for both signs, and use it inside the
   conditional T correction and the unconditional Tdag repair. Preserve all latest records;
   derive the helper's algebra/preparation premises rather than adding channel assumptions.
3. Prove the final helper-discard/data-observation equation for arbitrary supported Pauli axes
   and spectators, then compose with the complete QEC certificates above and audit the remaining
   sign/readout/correction mutations. The existing upstream `BaseCom` junk-channel theorem
   alone does not establish this canonical external-record endpoint.

The final combined integration build passed 4,010 jobs; all 28 expected proof gates across the
five new modules were accepted, with no proof escapes or formatting violations. Detailed
validation is recorded in `REVIEW_HANDOFF.md`. M3's original completion criterion is unchanged.

### M3 second integration: canonical axes and complete reset terms, 2026-09-08

The first of the three integration steps above is now proved. `CanonicalPaddedOperator`
identifies the actual canonical source partition with `Framework.pad_u` at reversed wire
`width - sourceWire - 1`, for every local matrix. `WireObservationOperators.axis` derives
the selected-axis operator law from the existing bit chart, independently of its spectator
coordinates. `CanonicalInjectionAxes.logical_word` and `.product` connect the actual signed
source operators and ordered products to the older circuit algebra. The latter also reverses
the factor list, because the older `paulis` helper multiplies in reverse order; this retains
phases even for repeated, noncommuting factors.

`CanonicalInjectionReset.t_kraus/y_kraus` identify every actual source service Kraus term with
the correctly indexed padded reset. `t_channel/y_channel` prove equality of the complete sums
on arbitrary input operators, including entangled old-port/spectator inputs. `t_invariant` and
`y_invariant` derive the preparation equations for every term from the exact named kets. No
clean-old-port assumption, supplied preparation equation, or discarded reset term enters these
theorems.

`InjectionBridgeControls` proves that omitting the old-one reset term changes the Y service's
trace on an old-one input from one to zero. It also proves that using the older product helper
without reversing the list changes the `X;Y` operator phase. The final combined build passed
3,907 jobs; all 26 expected gates across the five new modules were accepted, with no proof
escapes or formatting violations. The modules and controls are in the public imports and
repeatable review script. No OCaml production code or generated artifact bytes changed.

M3 remains open with two integration steps: actual external-record quarter/T/Tdag composition,
including derivation of the supported-axis algebra laws and every guard/sign; then final helper
discard and the complete ideal-rotation endpoint with mutation coverage. The generic helper
premises must still be discharged when assembling that endpoint. M4–M8 remain unchanged.

### M3 third integration: actual quarter-capsule branch instrument, 2026-09-08

`CanonicalQuarterCorrect.correct` now proves the exact `Instrument.eval` result for the existing
`quarterRot` syntax, for both signs and every call-fuel value. Its four ordered output states
contain the proved quarter rotation, helper readout and branch coefficient, together with every
external record write. The input is an arbitrary full-register operator. All old-value reset
terms are included, so there is no separability or clean-helper-input assumption.

`CanonicalInjectionRelations` derives the needed involution, Hermiticity, commutation and
joint anticommutation from bounded distinct source wires and a fresh helper. The Y preparation
equation is obtained from the actual canonical carrier by `CanonicalInjectionReset`, then
summed over all its Kraus terms in `CanonicalQuarterChannel.branch_channel`. Neither this
endpoint nor its concrete examples receives an assumed quantum compatibility equation.

`QuarterCapsuleControls.actual_source` identifies the positive and negative quarter corrections
inside the actual exported T/Tdag source ASTs. `quarter_correct` instantiates the common theorem
on arbitrary six-wire inputs and record stores. `negative_frame_matters` proves that omitting
the negative-arm frame changes the channel. A fresh OCaml export passed all ten refusal controls
and is byte-identical to the checked-in 28 original ASTs and 34 target mutations. The combined
build passed 4,159 jobs; all 25 expected gates across six new modules were accepted, with no
proof escapes or formatting violations.

M3 remains open. The quarter endpoint still explicitly retains its helper preparation/readout;
the next proof must trace out that helper and connect the data observation to the ideal rotation.
Then compose the quarter theorem inside the conditional T correction and unconditional Tdag
repair, preserving skipped-branch records, and finish the actual QEC endpoint/mutation audit.
The new axis-law producer requires distinct resolved wires. Existing duplicate/cancelling-factor
measurement examples do not establish injection coverage for such axes: the full supported-axis
endpoint must derive the same laws through signed normalization where those inputs are supported.
This condition is not a new language restriction or a claim that all M3 axis cases are closed.
M4–M8 retain their original scope.

### M3 fourth integration: quarter helper discard, 2026-09-08

`CanonicalQuarterDiscard.correct` proves the actual quarter-capsule evaluator result after
tracing out its Y helper. Each of the four branches equals one quarter of the signed ideal
rotation observed on the remaining wires, and preserves the complete external record store.
`sum_output` proves that summing those branches recovers the ideal rotation. The source input
operator is arbitrary, including correlations with the helper's old storage; all reset Kraus
terms are included. The endpoint derives commutation and preparation laws from the canonical
source words and actual carrier lookup, without supplied quantum compatibility equations.

`PreparedHelperTrace` proves the tensor trace, Y/X-readout weight, and complete reset/readout
equations. `CanonicalHelperDiscard` connects these to the actual canonical partition and helper
projector. The proof discards only the selected helper, retaining every other source wire in
the canonical spectator order. This is the quarter-discard component needed for composition,
not yet the final observation that discards every helper in a complete T/Tdag program.

`QuarterDiscardControls.emitted_correct` applies the common theorem to both quarter corrections
inside the exported T/Tdag examples, with arbitrary six-wire input operators and records. Its
Bell-state control verifies reset/readout with an entangled old helper, and its omitted-branch
control proves the resulting probability loss. The combined build passed 4,163 jobs; all 23
expected gates across the four new modules were accepted with no proof escapes or formatting
violations. A fresh OCaml regeneration again passed ten refusal controls and produced the same
28 original ASTs and 34 target mutations byte-for-byte. All four modules are in the public
imports and repeatable review script. No OCaml production code or generated fixture bytes changed.

M3 remains open for the conditional T correction, unconditional Tdag repair, their complete
record/observation composition and the final QEC ideal-rotation endpoint with mutation coverage.
The bounded distinct-axis/fresh-helper hypotheses have not been relaxed: all supported repeated
or cancelling axes still need derived signed-normalization laws. M4–M8 retain their scope.

### M3 fifth integration: complete T/Tdag capsule instrument, 2026-09-08

`CanonicalTComposition.correct` now composes the actual T-injection prefix with the proved
conditional positive quarter capsule and unconditional negative repair. It gives the complete
canonical source evaluator result, including all quantum operators and external records, for
arbitrary full-register inputs and every call-fuel value. A skipped correction preserves its
entire incoming state. The negative repair carrier is required only when `r.neg = true`:
positive T must not acquire an extra source-capacity requirement from an unexecuted repair.

`CanonicalTResetChannel.branch_channel` lifts the existing T-projection cancellation through
every old-value term of the actual canonical T reset. Its `branch_discard` proves that each
prefix branch, after the ideal conditional quarter correction and helper discard, equals one
quarter of the ideal T rotation. The Y carrier used in this calculation is a mathematical
reference on the same wire, not an additional emitted service. Preparation and commutation
laws are derived from source wire checks and the actual carrier lookup.

`TCompositionControls.source_composed` uses the actual exported source bodies at their actual
five/six-wire capacities. `branch_count` proves 10 T and 40 Tdag output branches, accounting for
skipped and executed quarter capsules. `unused_repair_unavailable` confirms that the positive
case succeeds without a sixth wire; `skipped_correction` preserves every skipped record.
`qec_observed_composed` connects the actual QEC output observations from the common complete-file
certificate to this composed source instrument, for arbitrary declared data input operators
and initial record stores. The final combined build passed 4,164 jobs; all 19 expected gates
across three new modules were accepted, with no proof escapes or formatting violations.
Fresh OCaml regeneration again passed ten refusal controls and produced byte-identical
28 original ASTs and 34 target mutations. Public imports and review targets include the modules.

The review also proved `reassociation_changes_error`: the existing `follow` operation cannot
be reassociated without conditions, because the first reported error can change. Future
sequencing/expansion proofs must preserve the interpreter's nesting or prove the necessary
success conditions. This is a checked proof-obligation control, not a change to the language.

M3 remains open at the final observation step: compose the quarter and T-prefix discard
equations into a single observation that removes every helper, then prove the full signed
T/Tdag ideal-rotation endpoint and its mutations. The complete capsule instrument above still
retains the quarter helpers explicitly. All supported repeated/cancelling axes also need their
derived signed-normalization laws. M4–M8 retain their original scope.

### M3 sixth integration: complete selected-data channel, 2026-09-08

`SelectedTChannel.correct` proves the actual canonical `injectTRot` evaluator, followed by
discarding every unselected wire and summing its branches, equals the signed ideal rotation
on the selected data matrix. The conditional positive quarter and unconditional negative
repair are both actual capsule executions. `prefix_total` gives one quarter of that ideal
channel for each of the four T-prefix outcomes, including all subsequent correction outcomes.
Positive T still requires no unused negative-repair carrier. Inputs are arbitrary full-register
operators, and the theorem holds for every call-fuel value.

`DisjointHelperObservation.factor` constructs the remaining observation after discarding any
disjoint helper from classical wire selections. This connects all helper-discard components
to one data observation without supplying a quantum compatibility equation. `SelectedDataAction`
transports ordered Pauli products and rotations, retaining repeated-factor phases. Its initial
recovery theorem removes the canonical zero-scratch embedding. `SelectedQuarterInstrument`
proves each observed quarter output and their sum; `CanonicalDataDiscard.quarter_correct`
also retains the complete external records of the actual evaluator.

`DataDiscardControls.full_source_ideal` instantiates the common evaluator theorem on the actual
exported T/Tdag bodies at five/six source wires. `qec_ideal` connects their actual QEC output
observations to the signed rotation on an arbitrary three-qubit caller input, using the proved
declared-input width equality and canonical input recovery. No physical encoder or component
channel equation is supplied by the example. The theorem sums final branches; it is not a new
closed formula for the complete distribution of all internal record outcomes. The earlier
exact capsule instrument and source/QEC record correspondence remain available separately.

Validation: the final combined build passed 4,170 jobs. All 42 expected gates across six new
modules were accepted, with no proof escapes or formatting violations. Public imports and
review targets include the modules. Fresh OCaml regeneration passed all ten refusal controls
and produced byte-identical 28 original ASTs and 34 target mutations. All 24 positive corpus
artifacts and seven raw pairs remain current; five deliberate negative controls were preserved.
Logs and the exact-name audit are listed at the top of `REVIEW_HANDOFF.md`.

M3 remains open for the full supported-axis extension and the final instrument/mutation audit.
The injection theorem still requires distinct selected axis wires; the ordered-product
transport's repeated-factor coverage does not discharge that restriction. Review of
`compiler/lib/rules1.ml:check_pauli_factors` confirms the existing production contract permits
same-kind repetitions and rejects mixed kinds on an aliased wire, while symbolic separation
is an explicit obligation. The extension must cover those admitted repeated/cancelling cases
without imposing a new language restriction. M1–M2 remain complete; M4–M8 retain their scope.

## Distinct stronger implementation theorem

M1–M7 target a certifying compiler: every successfully certified output is correct, and coverage
must match the declared supported language. This eliminates the need to trust OCaml for an
accepted artifact's semantic correctness. It does not prove arbitrary uncertified OCaml output
correct or prove the implementation always returns a certificate for every valid input.

M8, if literal universal correctness of the existing OCaml executable is required, is a separate
mandatory implementation-refinement milestone: connect its parser, compilation rules and
printer to a verified specification, including their successful-output behavior. A verified
reference implementation alone does not discharge equivalence to the existing OCaml program.
An alternative is to replace the trusted production path with a verified implementation and
prove its specified input coverage. This is a substantial additional undertaking; it must not
be reported as completed merely because the certifier accepts the regression corpus.

Recommended bounded delivery: M1–M7, with the precise claim “certified parametric QPPM-to-QEC
semantic preservation under explicit ideal service contracts.” M8 remains explicitly required
for the stronger unconditional implementation claim. No elapsed-time or percentage estimate
is asserted by this plan; completion is measured by the listed exit criteria.

### M3 completion: exact certified injection instruments, 2026-09-08

`CertifiedInjectionInstrument.correct` is the final reusable endpoint. For a common dynamic
quantum certificate whose actual source body is an injection capsule, it proves both execution
of the actual complete QEC program and equality of its selected-data output instrument with
`InjectionRecordInstrument.ideal`. No component channel equation is supplied. The certificate
supplies declared-code encoding, placed logical operations, preparation, merge/split, syndrome
extraction, decoding, guards and output observations; the injection proof derives the remaining
canonical carrier, axis and reset algebra. All code families and virtual placements admitted by
the common certificate remain available. Physical connectivity is not assumed.

The ideal instrument is an explicit ordered list of subnormalized states with the full record
store. Every quantum output is the signed ideal pi/8 rotation, scaled by its branch weight.
Positive T has ten outputs (two of weight 1/4 and eight of weight 1/16); Tdag has forty (eight
of weight 1/16 and thirty-two of weight 1/64). Prefix records m[0:2] are written on every branch;
the conditional correction writes m[2:4] only when taken; the Tdag repair writes m[4:6]. All
other incoming records are preserved. Quarter capsules have four equally weighted outputs for
either sign. Both executed and skipped helpers are discarded from the final selected state.

`CanonicalCompatibleAxes.laws` proves Hermiticity and involutivity of the actual ordered product
under R1's existing factorwise contract: equal wire indices have the same Pauli kind. Repeated
and cancelling factors are included. The canonical quarter/reset/composition/data-channel
proofs have `_compatible` variants; all 34 pre-existing theorem signatures are retained.
`SelectedTCorrectness.correct` proves the complete source instrument for arbitrary input
operators, including correlations with old helper storage, arbitrary selected spectator data,
and every evaluator fuel value. Carrier bounds and disjointness from the selected data are
explicit. The positive capsule does not require an unused negative-repair carrier. Parametric
call/loop composition and record-base rebasing remain in M5, as originally planned.

`InjectionInstrumentControls.qec_instrument` applies the reusable endpoint to both original
OCaml exports and arbitrary three-qubit caller inputs. `axis_qec_instrument` does the same for
four freshly generated repeated/cancelling-axis exports, certified by the common producer in
`InjectionAxisCertificate.generated`. `FullResourceCertificate` retains the complete actual
T/Y/joint-CCZ delivery coverage from the first integration. CCZ is the emitted joint resource
service; this does not invent a separate CCZ injection capsule absent from the compiler.

`InjectionMutationControls.all_rejected` checks ten actual-output mutations: missing plus
preparation, wrong conditional frame, wrong data axis, wrong helper X readout, lost guard,
missing conditional Y preparation, missing T delivery, missing Tdag repair preparation,
missing Tdag sign frame and wrong guard selector. `no_quantum_receipt` uses producer
completeness to prove that none can have a common quantum certificate, for any proposed
width, capacity, placement or inventory at the audit's context and budgets. The OCaml audit
also refuses aliased mixed-kind axes for both signs.

Validation: the final combined build passed 4,179 jobs; all 92 expected proof gates across the
15 audited modules passed, with no proof escapes or formatting violations. Regeneration preserves the original 28-AST/34-mutation
aggregate exactly and adds a separate four-AST/ten-mutation injection audit. The original ten
parser/R1/export refusals and two new mixed-axis refusals pass. Seven raw artifact pairs still
match, and all 24 positive corpus examples regenerate identically; five intentional negative
artifacts are preserved. The review script regenerates and compares both fixture aggregates
and includes the new public proof targets.

This closes M3's original local-injection criterion. The exported-AST association and OCaml
implementation remain at the documented M6/M8 trust boundary. Symbolic ppmrot, uniform
parametric composition, production-wide certification and final cleanup retain M4–M8.


### M4 completion: exact symbolic rotation preservation, 2026-09-08

The common `DynamicFileQuantum.certify` pipeline now accepts and proves exact abstract
`ppmrot` execution. `RotationMatching.accepted_iff` connects independently evaluated source
and target axes, signs, exponents, logical indices, magic counts and both service bands.
Rounds must equal the positive declared code distance. Bands must be ordered, and the
nonempty evaluated axis must satisfy the existing factorwise commutation contract. A printed
commutation flag cannot bypass this check; symbolic aliases are checked after evaluation.
Repeated/cancelling factors and distinct logical ports within one code block are retained.

`RotationPrimitive` proves the exact unitary, trace, codespace and encoder transport laws.
`CanonicalRotation.correct` derives the actual source equation. The final reusable endpoints,
`CertifiedRotationInstrument.correct` and `SelectedRotationInstrument.correct`, connect actual
certified QEC execution to the signed exact rotation, including selected data and entangled
spectators. There is one output branch and the complete incoming record store is preserved.
The common dynamic execution, positivity, probability and coverage theorems include rotation.
No per-example quantum model or assumed component channel equality is added.

`RotationCertificate.generated` certifies actual positive/negative XYZ and cancelling YY
exports for every natural exponent, without enumerating exponent values.
`RotationInstrumentControls.qec_instrument` proves their result on arbitrary three-qubit
input operators. Additional actual exports exercise symbolic alias checks and LP2 logical
indices. Nine mutations of sign, exponent, magic count, physical band, record band, rounds,
axis, logical index or operation presence cannot obtain a common quantum certificate at the
audit environment, for any proposed capacity, placement or inventory.

Regeneration found and fixed omitted rotation workspace in R1 allocation cursors/header bounds,
physical/record rebasing, and QEC touched-block/resource totals. Subsequent allocations now
start after the explicit reservations. The corpus writer uses guarded atomic replacement.
The corrected accounting exposes three previously hidden M5 obligations: Shor/Shor,
Shor/Shor_LP2 and Shor/ShorLegacy need a sound bound for table-valued per-trip workspace in
qftInv. They are explicitly refused; their old QEC artifacts were neither regenerated nor
certified. M5 must restore them with a justified bound and rebasing/freshness proof.

Validation: the final combined build passed 4,190 jobs; all 127 expected proof gates across
25 scoped modules passed with standard axioms only, no proof escapes or changed-line format
violations. All 103 pre-existing theorem signatures compared against the pre-M4 snapshots
are preserved. OCaml tests pass. Fresh generation matches the six-original/nine-mutation
rotation aggregate, the four-original/ten-mutation injection aggregate, and the updated original
28-AST/34-mutation aggregate. Seven raw artifact pairs match. The corpus has 21 matching
positive outputs and five preserved intentional negative artifacts; the three Shor refusals
above keep the full corpus/review command non-green until M5. Two positive QEC files were
regenerated: DJ/DJ.qec and Primer/primer.qec.

This closes M4 under its original exact abstract operation criterion. The service must realize
UρU† with its internal workspace correctly initialized and returned/discarded. The checked magic
count is resource metadata, not a finite synthesis proof for arbitrary exact angles. See
[ROTATION_CONTRACT.md](../../../FormalRV/Compile/ROTATION_CONTRACT.md). Uniform loops/calls remain M5; production raw-file
certification and unconditional OCaml implementation refinement remain M6/M8; final acceptance
and cleanup remain M7. No full-compiler correctness claim is made by this milestone.


### M5 progress: exact symbolic table bounds and fuel stability, 2026-09-08

M5 remains open; the original uniform-composition criterion is unchanged.

- `SourceFuel` proves readiness-based stability of actual source expansion and execution
  under additional call fuel, for every source constructor and arbitrary contexts.
- `TargetFuel` proves success-based stability of the independent target expansion and
  execution when either syntax depth or call fuel increases. `CertifiedFuel.correct`
  lifts these laws through the common quantum receipt, retaining complete output lists.
- `ResourcePitch` proves finite envelopes, ordered and disjoint reservations, loop bounds,
  rebasing, descending offsets and total-Nat division bounds. Counterexamples rule out
  shrinking per-trip pitches and division by a possibly zero denominator endpoint.
- The user approved QEC-only `tablemax(table, bound)`. `QParamQEC.TableMax` proves its
  exact finite-maximum semantics, least-upper-bound property, and the R1 table-read
  bound rule for arbitrary nonmonotone tables. `SymbolicPitch` connects the semantic
  schedule to actual QEC expression evaluation, with explicit invariant-base/pitch premises.
- R1 now translates both endpoints of each rotation service band into fresh storage.
  `BandRelocation` proves exact width, translation and composition. The local rotation
  matcher accepts this relocation; global reservation disjointness is still mandatory.
  M4's original exact-endpoint checks are replaced by exact local width and fresh global
  placement at M5. Same-width out-of-header mutations
  must be rejected by file scope; wrong-width mutations fail the local matcher.
- `ArtifactRead.toSource` is now partial because the approved QEC-only index constructor
  has no source-language image. `toSource_correct` proves evaluation preservation for
  every accepted conversion. Nested QEC commas and half-open bands have explicit controls.
- All 29 QPPM example sources compile: 24 positives and 5 preserved negative controls.
  Five positive QEC siblings were regenerated, including all three Shor examples. The
  original 28/34, injection 4/10, and rotation 6/9 exported fixture sets remain byte-identical.

Remaining M5 work is the uniform connection from local iteration/call obligations to the
common quantum producer for all supported syntax and placement cases. `ParametricReplay`
provides the generic iteration plan; `ParametricExpansion` and the new actual-compiler
parametric loop/nested/call fixtures are being connected and checked. The complete OCaml
bound-walk refinement is also not established by the individual arithmetic/table rules.
M6-M8 retain their separate production, acceptance and literal implementation obligations.

The broad OCaml test run currently reports failures in `resource_lifetimes`,
`system_surgery`, `system_injection`, and `system_surgery_consumer`; focused R1 rotation
and table-bound tests pass. These failures must not be reported as a passing full suite.


### M5 checked progress: uniform loop quantum execution, 2026-09-08

`ParametricRotationCertificate.generated` proves acceptance by the common quantum producer
for every natural trip count and exponent of the actual OCaml-exported rotation loop.
`ParametricRotationCertificate.correct` (in `ParametricRotationCorrect.lean`) then proves
both actual interpreters agree with the same complete output list, for arbitrary input
operators, source record stores, target outcomes, and every syntax/call budget above the
certified budgets. Zero trips are included. The rotation service retains M4's documented
abstract exact-operation contract.

The separate actual loop, nested-loop and gadget-call fixtures all have kernel-checked
byte/AST association proofs. Only the direct loop currently has the universal quantum
producer theorem above: text association of nested/call fixtures is not their quantum proof.
The ancilla-overlap and record-overlap mutations successfully decode and fail global scope.
An old M4 record mutation [1,5) was a valid equal-width translation inside its larger header;
it is now an actual wrong-width mutation [1,6). The nine mutation-impossibility theorems pass.

`ResourceComposition.schedule_check` and `schedule_with_prefix` discharge the actual global
band checker from local per-iteration checks, allowing several bands, nested schedules,
static reservations of both guard branches, and earlier reserved bands. `FrameComposition`
proves independent physical/logical/syndrome/record frame composition. `IndexScope` proves
binder independence, including table maxima. `ParametricControlFlow` connects descending
source order and guarded joins to the replay plan; a skipped join preserves active bindings
and records while reserving its storage. These results complement the ascending-loop, call,
empty-loop, and sufficient-fuel laws.

Reviewing the fresh nested artifact found addition reassociation missing from the independent
renderer. `ArtifactSurface.appendSum_correct` proves the added normalization preserves Nat
evaluation without moving monus terms. Header and half-open-band table maxima also exercise
the full QEC file reader, alongside the independent source/target reader controls.

Current validation: the full OCaml `dune runtest --force` passes in the shared checkout,
superseding the four failures recorded above. All 29 corpus sources compile; 24 positive
outputs match and five deliberate negative artifacts are preserved. The repeatable review
script now includes the parametric fixtures and the new composition/quantum targets.

M5 is still open under its original criterion. The remaining work is bounded as follows:
1. Connect the structural composition laws to the common producer uniformly for the other
   supported compiler forms and placements, including actual nested/call and mixed guarded
   preparation/measurement programs. The direct rotation-loop theorem is not that coverage.
2. Prove soundness and binder freedom of the complete supported symbolic bound walk,
   assembling the checked arithmetic/table rules into the algorithm's accepted-result theorem.

These are M5 obligations. Exact raw-byte production-wide certification and the literal OCaml
implementation refinement retain M6 and M8; they are not silently absorbed by these proofs.

Final Lean validation for this checkpoint: the combined component/M4/system integration build
passed 4,202 jobs. The full-file table-maximum controls and string-prefix specification passed
in the separate 2,012-job build. All 110 expected proof gates across the 21 M5 modules were
accepted with standard axioms only. The four saved fixture aggregates match fresh exports.


### M5 actual-corpus review: nonzero offsets and surgery loops, 2026-09-08

Reviewing `QParamPPM/LoopMerge.qppm` and `GadgetLoop.qppm` found a real declaration bug:
addresses reach `base + 2*n - 1`, but the declared width was `2*n`. Both old witnesses used
`base=0`. Both headers now include `base`; their QEC and system siblings were regenerated.
`CorpusParametricBounds` proves bounds against the actual parsed headers for all natural
`base,n`, including zero trips, following the actual gadget arguments and placement map.
Kernel-checked counterexamples reject the former width at `n=1,base=1` for both programs.

The exporter has a repeatable `--corpus-parametric-audit` mode which reads those real source
files, invokes the actual compiler, and retains source text, source AST, QEC text, and target
AST. The review script regenerates and compares this additional aggregate. Fresh and saved
exports match. `CorpusParametricSurface` associates both printed QEC artifacts with their ASTs.
These are exported-source associations; this does not prove the OCaml parser itself correct.

The artifact checks exposed missing sum normalization in the Lean renderer. `IndexNormalization`
now collects coefficients in first-occurrence order and puts literal sums last. Its eight
proof gates establish preservation for arbitrary Nat environments and arbitrary tables, through
addition, multiplication, monus, powers, division, remainder, and table maxima. The renderer
uses this proved transformation. Subtraction operands are never reassociated across monus.

`CorpusParametricSurgery.local_checked` checks the real emitted loop body for every positive
`n`, every `base`, and every trip index: explicit helper-plus preparation, declared merged code,
parent counts, extraction workspace, split outputs, final outcome selector, and frame matching.
`loop_physical_checked` proves all helper/check/extraction bands disjoint and bounded across
all iterations. `missing_plus_refused` rejects deletion of the preparation for every valuation.
The general quantum receipt remains a separate obligation from these local and resource laws.

`CorpusQuantum.generated` supplies common-producer receipts for both real programs at
`n=2,base=1`, using the actual Surface code rank/sign certificate and all five declared inputs.
The execution endpoint uses those receipts and the sufficient-fuel theorem, retaining arbitrary
input operators, records, and outcome branches. This is a concrete whole-file quantum check at
a nontrivial valuation, not a universal quantum theorem in `n,base`.

M5-M8 remain open. The two M5 obligations in the preceding checkpoint remain the finish line:
uniform common-producer coverage of all supported composition/placement forms, and soundness
and binder freedom of the complete supported bound walk. M6 must connect production raw files,
M7 must complete acceptance/cleanup, and M8 must discharge literal OCaml implementation
refinement. The new example checks supply regressions and intermediate obligations for those
endpoints; they do not replace the endpoints with a finite corpus claim.

Validation for this checkpoint: all 31 new proof gates are accepted using standard Lean axioms
only; no sorry, custom axiom, or native decision oracle is introduced. The corpus quantum
integration build passed 3,934 jobs, including the public arbitrary-input and sufficient-fuel
execution theorem and the five-input-width check. The full OCaml `dune runtest --force` passed.
All 29 QPPM sources compile; all 24 positive QEC artifacts match and five deliberate negative
controls are preserved. Both repaired QEC/system sibling pairs match fresh regeneration and
pass their second lowering check. The full-system corpus check was stopped during the large
Shor lowering; it is not reported as passed. The repeatable review script includes the new
corpus fixture freshness and all new proof endpoints.


The broader renderer/parsed-artifact integration build also passed all 3,708 jobs, including
signed non-CSS code declarations, decoded mutations, preparation and encoded-file receipts.

A final OCaml review found a distinct machine-arithmetic bug: `Gexpr.fold` could wrap constant
addition, multiplication or powers; `norm`/`collect_sum` could wrap collected coefficients.
The new regression first failed on silently accepted `max_int + 1`. Checked arithmetic now
refuses these operations instead of emitting a different Nat expression, and the witness
evaluator shares those checks. Zero/one powers short-circuit even at a maximal exponent.
Eleven refusal controls include a real parsed measurement loop with bound `2^Sys.int_size`;
five boundary controls ensure valid endpoints and zero cases still work. The full OCaml suite
passes with the fix. This is explicit refusal of unrepresentable compile-time arithmetic,
not arbitrary-precision compilation: full unbounded-Nat production coverage and literal
OCaml/Lean arithmetic refinement remain M8 obligations, under the unchanged language goal.


### M5 bound walk closed; syntax composition and universal examples, 2026-09-08

`SymbolicBoundWalk.sound` now proves the accepted-result law for the complete recursive
interval algorithm. Its proof-producing constructors cover all index constructors: addition,
multiplication, monus, total natural division, supported powers, zero/positive/symbolic modulus,
arbitrary table lookup and finite table maxima. Every successful bound is binder-free and
bounds demand at every trip for every parameter/table valuation. Captured endpoints and
unsupported powers explicitly refuse. `reservation` connects that bound to the complete
loop allocation. `BoundNormalization` proves the folder preserves binder freedom;
`BoundInterval` proves each interval constructor, including the division-by-zero edge case.
This closes the second M5 obligation recorded above. Literal OCaml implementation refinement,
including its machine arithmetic and optimizer, remains M8.

The actual R1 compiler now retains its successful bound queries in the compile result.
`bound_walk_export.exe` captures 385 distinct queries from 24 actual source files, including
Shor. `CorpusBoundAudit.all_checked` checks every emitted bound against the certified algorithm
using proved sum normalization. `emitted_bound` proves each actual captured ceiling is valid
for all parameter/table valuations. These are symbolic theorems, not witness evaluations.
Seven additional kernel-checked controls exercise zero divisors, positive/symbolic remainder,
finite maxima, captured binders and unsupported exponent combinations. Fresh query exports
match the saved aggregate; the repeatable review script regenerates and hashes it.

`SourceComposition.Derivation.plan` recursively builds replay plans from original source
syntax and local matching obligations. It covers sequencing, runtime guards, embedding,
parameter conditionals, ascending/head-first/descending loops and resolved calls with their
actual argument/placement context. `TargetComposition.Derivation.expands` separately derives
actual target decoding from complete protocol, primitive, preparation, guard, loop and call
nodes with continuations. Neither requires a supplied whole expanded replay plan or target
expansion equation. `ParametricFileCoverage.complete` connects these recursive derivations to
the common quantum producer, with explicit independent code/layout/scope/canonical checks.
These structural constructors do not themselves discharge their local matching obligations
for every possible OCaml output; they must not be mistaken for unconditional compiler coverage.

The actual OCaml-exported direct loop, gadget-call loop and nested loop now exercise that
recursive producer endpoint uniformly in all their dimensions and exponents. The call fixture
checks the actual hidden base arguments, scalar binding and identity-generator placement.
The nested fixture proves row-major reservation order for arbitrary dimensions, including
zero dimensions. Whole-file scope and canonical input checks are discharged; the common
producer uses the declared Surface code's signed rank certificate and generated encoder.
`ParametricComposedCorrect` exposes exact source/target execution for the actual call and nested
artifacts, with arbitrary input operators, records and outcomes, at every syntax budget >=256
and call fuel >=8. Extra fuel cannot change the result.

M5 remains open under its unchanged original criterion. The outstanding obligation is now
uniform producer coverage for the remaining supported mixed surgery/preparation programs and
placements, particularly guarded active-port/record joins. The new recursive constructors
handle these forms conditionally, but their local matching and global/canonical checks still
need to be discharged uniformly for actual compilation. The ordinary measurement-loop and
gadget examples retain their earlier local universal surgery proofs and concrete whole-file
quantum receipts; those are not universal whole-file quantum theorems. M6-M8 are unchanged.

Validation: all 64 new proof gates pass with standard Lean axioms only. The full OCaml
`dune runtest --force` passes. All 29 corpus sources compile; 24 positive QEC artifacts match
fresh output and five deliberate negative artifacts remain preserved. The saved bound-query
aggregate matches fresh export. The review script includes the new bounds, syntax and quantum
endpoints and passes PowerShell syntax parsing. No new full-system corpus pass is claimed.

The final combined bounds/composition/corpus quantum integration build passed all 3,958 jobs.


### M5 guarded-loop quantum coverage and actual-output repairs, 2026-09-08

`GuardComposition.Loop.correct` now proves whole-file quantum execution of the actual
`checked_guarded_loop.qppm` OCaml export for every natural trip count, including zero,
and all syntax budgets >=128 and call fuels >=8. Each iteration delivers T, measures its Z
through the complete emitted merge/extract/decode/split protocol, and conditionally delivers
Y to the same source ancilla slot. The proof quantifies over all input operators, initial
records and target outcomes. It uses the common quantum certificate producer, the actual
Surface [[1,1,1]] declaration and a checked rank/sign witness; no quantum compatibility law,
accepted certificate, or whole-program matching equation is supplied as a hypothesis.

`GuardedCycle` carries reservation and active bindings separately through all incoming branch
cursors. An unconditional preparation establishes the measured port independently of old
branch-specific ports; measurement establishes the new selector; the conditional preparation
and skipped branch both reserve the next block. `outputs_ready` inductively preserves the
reservation and latest-record freshness invariant. `GuardedLoopExpansion` proves expansion
of both original source syntax and the complete emitted target syntax. `GuardedLoopScope`
proves disjoint physical/logical bands, record scope, repeated empty syndrome bands, declared
ceilings and canonical source-port bounds uniformly. `FlatAncillaLayout` checks arbitrary
family sizes and action extensions without enumerating a witness inventory. The whole-file
quantum proof checks the actual target actions under that layout. The branch cursor lists
may grow exponentially; this is a semantic coverage theorem, not a performance claim.

Actual-output review found two certificate-coverage mismatches. R1 flattened directly nested
runtime guards into a conjunction, whereas the source-aligned replay needs nested guard
entries. It also erased guards whose parameter-selected body was empty. R1 now preserves
both structures. The new exporter regression failed on the nested form before the fix and
checks both structures after compilation of actual source files. `ActualGuardComposition`
contains accepted common quantum certificates and fuel-stable execution theorems for the
actual nested and empty guard exports. The empty source fixture uses a constant-false
parameter branch, because the OCaml source parser has no standalone `skip` statement.
These are coverage repairs; no claim is made that flattening adjacent guards itself changed
the ideal quantum channel.

`SourceComposition.Derivation` also now covers the emitted conditional-frame atom directly:
R1's `when ...: frame ...` optimization is different from a retained target block guard.
Its existing `Derivation.plan` theorem checks that new case. `AffinePlacement` proves
embedding-base addition, preservation through identity gadget calls and loop binding, and
correct quotient/remainder logical addressing for arbitrary positive code k. Actual OCaml
calls support identity placement; shifted embedding is supported separately. These generic
placement lemmas do not claim arbitrary unsupported call maps have been compiled.

M5 is still OPEN under the unchanged original criterion. The guarded-loop family is now a
universal whole-file result, rather than local surgery checks or concrete witness evaluation.
The remaining M5 deliverable is a uniform compiler-output coverage induction for the remaining
supported mixed programs. Its specific obligations are:

1. Discharge local matching for every supported emitted leaf under the compilation context,
   including arbitrary supported data embeddings, gadget scalar arguments, ancestor resource
   bases and active prepared-ancilla mappings. The new affine laws are ingredients, not that
   compiler-context invariant.
2. Carry latest-record exports and active bindings across arbitrary mixed gadget returns,
   nested/empty loops and guard joins, with source well-formedness obligations stated
   independently of certificate acceptance. The guarded cycle above closes one important
   branch-join pattern, not every possible emitted program.
3. Derive the global resource, layout and canonical-port checks from those compositional
   invariants and the proved symbolic ceilings, then feed the existing syntax-directed common
   producer. Supplying those checks or a whole replay plan as assumptions is not closure.

This is the existing M5 coverage obligation, made concrete; it is not moved into M6 or M8.
M1-M4 remain complete at their recorded interfaces. M6 still owns exact raw-file production
certification and the public endpoint; M7 owns the fixed acceptance matrix and cleanup;
M8 owns literal OCaml/parser/machine-arithmetic refinement. The new exported AST proofs do
not silently discharge the raw-text/parser connection.

Validation: the 36 new proof gates pass with standard Lean axioms only. The full OCaml
`dune runtest --force` passed, including the new actual-output guard regression. Fresh corpus
compilation passed all 29 sources: 24 positive artifacts are identical and five deliberate
negative artifacts remain preserved. The new three-fixture export matches freshly generated
output by SHA256. `ReviewQecExamples.ps1` regenerates and hashes the aggregate, builds the
new endpoints, and passes PowerShell syntax parsing. No full lower-to-system corpus run is
claimed for this increment.

The final integration build passed all 4,224 jobs, including the earlier code/dynamic,
injection, rotation, parametric call/nested-loop, bound-corpus and corpus-quantum endpoints.
The OCaml suite passed again after simplifying the redundant guard-lowering branches;
the final guard-fixture SHA256 comparison also passed.

### M5 increment: symbolic latest writers and an actual compiler counterexample (2026-09-08)

Review found a semantic error in R1's ordinary record exports. After writes to `c[i]` and
`c[j]`, a later read of `c[i]` skipped the newer `c[j]` export on syntactic mismatch. When
the parameters coincide, the guard must instead read the second measurement. A concrete
source puts an X frame between the measurements so their outcomes can differ. The old
compiler selected record band `[0,2)` instead of `[2,4)`.

`compiler/test/fixtures/translation/RecordAlias.qppm` retains that source, and
`Examples/CompilerExport/RecordAliasSnapshot.lean` retains its actual pre-fix OCaml output as
a deliberate negative artifact. `RecordAliasControls.no_quantum_receipt` proves that this
source/target pair cannot have the common quantum certificate at the aliased valuation,
regardless of width, placement or inventory. This is an impossibility result for the
certificate and a wrong-latest-pair proof, not a new density-matrix inequality theorem.

R1 now refuses to skip any possibly aliased newer export. Proven pointwise separation is
checked before closing over enclosing loop intervals, preserving valid reads of `c[i]`
after a write to `c[i+1]`. Escaping loop exports still require their existing range/inversion
evidence. Ambiguous last-writer/guard-join cases are explicitly refused; this increment does
not add an SSA phi instruction or claim those refused programs are covered by M5.

The new Lean infrastructure supplies 28 checked proof gates:

- `Compile/RecordLedger.lean`: concrete latest-writer lookup agrees with chronological
  execution; newest-first concatenation, rebasing, optional disjoint writes, positive-stride
  affine loop exports and ordered chunk resolution preserve the selected writer.
- `Compile/SymbolicRecordLookup.lean`: a proof-producing comparison/lookup is sound for all
  scalar and table valuations and every permitted combination of guarded writes. Unknown
  aliasing blocks older exports. Its checked comparator covers folded equal indices and
  distinct constant offsets of a common base. It is not a refinement theorem for the whole
  OCaml normalizer or interval matcher.
- `Compile/RecordComposition.lean`: the record-history invariant starts from arbitrary
  incoming records, extends with executed/optional writes, and survives preparation and
  reservation changes. Successful symbolic selection supplies the conditional-frame
  constructor of `SourceComposition.Derivation` for every incoming branch cursor. Factor
  grounding and the source/target index relation remain explicit local premises.
- `Examples/CompilerExport/RecordAliasControls.lean`: the actual negative output is rejected,
  a separated valuation is accepted, and symbolic alias, uncertain-write, latest-write and
  saturating-subtraction controls are checked. A universal optional-write theorem proves
  that `i+1` cannot overwrite the selected result at `i`, on either branch.

The compiler regression has ten controls covering actual miscompilation, symbolic and
saturating aliases, exact replacement, disjoint indices/registers, gadget returns, guarded
writes, empty loops and pointwise separation inside a loop. Refusals must report the expected
alias reason, rather than merely throw some compiler error. The historical negative export
is intentionally not regenerated as a positive artifact. The regular review script now builds
its Lean rejection controls as well.

M5 remains OPEN under the original criterion. The general induction must still establish
the context/active-port invariants for every supported emitted leaf and mixed control-flow
program, connect actual R1 export operations to the proved record-history operations, and
derive the global layout/resource/canonical checks. The conditional-frame constructor above
consumes local history and grounding evidence; it does not assume a whole replay plan or
prove that R1 establishes that evidence everywhere. M1-M4 remain complete at their recorded
interfaces; the distinct M6, M7 and M8 obligations above are unchanged.

Validation: the 28 new gates pass using only standard Lean axioms. The integration build
passed 3,977 jobs, including the guarded-loop, nested/empty-guard, corpus quantum, composed
parametric and symbolic bound-audit endpoints. Fresh compilation of all 29 corpus sources
succeeds: all 24 positive artifacts are byte-identical, and the five deliberate negative
artifacts are preserved. The full OCaml suite passed after the compiler fix and again with
all ten controls, including strict checks of refusal diagnostics. The temporary pre-fix
capture mode was removed. No complete lower-to-system corpus rerun or literal parser-to-Lean
refinement is claimed for this increment.

A subsequent broad `lake build FormalRV` did not pass. It exposed failures outside the files
changed in this increment: `QParam/Ex2_Adder.lean:211` and `Ex5_CallCapture.lean:104` lack the
reverse-name premise required by call elaboration; `Ex4_CtrlInvEmbed.lean:430` refers to
`invFreeBody`; `Ex3_MeasUncompute.lean:461` and `ExD_CtrlEmbedIte.lean:640` have stale
measurement/control-lowering obligations. The broader build was stopped after recording
these five failing modules, rather than weakening their theorem statements. The full log is
`compiler/_scratch/m5-record-aggregate.log`. This increment therefore claims the named M5
integration targets and OCaml suite, not a clean aggregate repository build. These additional
example failures must be reconciled in the existing M7 acceptance/cleanup work; they do not
change the proved interfaces of M1-M4.

### M5 increment: universal measurement construction and exact parent demand (2026-09-08)

The local measurement-template obligation is now proved independently of any particular
code, operand list, parameter valuation or incoming allocation base. The new endpoint
`SurgeryComposition.measurement` constructs the existing source-directed measurement
derivation without assuming a successful protocol check, matching atom or replay plan.
Its local premises are positive logical count/round count, a nonempty commuting operand
list with in-range logical indices, the merged-type declaration, factor grounding and
incoming resource/record ceilings. It does not assume quantum channel equality.

The construction consists of four reusable modules:

- `ParentCount`: the natural-index equality indicator, first-parent contribution and
  accumulated count agree with deduplication of the actual `(family, block)` addresses.
  These laws hold for arbitrary operand lists and parameter/table valuations. Logical
  indices and Pauli axes do not distinguish parents. Operand count bounds the exact count.
- `SurgeryEmission`: the full eight-instruction template includes explicit helper `|+>`
  preparation, fresh per-round checks, exact parent extraction, separate syndrome/outcome
  decodes and a split yielding the original target. Every local protocol field and prior
  allocation condition is proved; final-pair freshness follows from incoming ceilings.
- `SurgeryComposition`: generates exact symbolic parent demand, proves its capacity bound
  and supplies the common source-directed measurement constructor for every incoming cursor.
- `SurgeryScope`: derives physical and classical band checks from that allocation arithmetic.
  Arbitrary trip-dependent targets/environments fit a uniform operand-count pitch; the loop
  result includes a checked prior allocation prefix and covers zero trips.

The reference expressions expose R1's arithmetic before its OCaml simplifier. The proofs do
not establish literal implementation refinement of that simplifier or of the entire R1
walk. Nor does the new measurement constructor prove the grounding/context premises for
all caller scopes. Those boundaries are explicit, rather than hidden inside a certificate.

`SharedParentFixture` is freshly exported from the actual OCaml compilation of
`compiler/test/fixtures/translation/SharedParent.qppm`. Its source-declared `[[4,2,2]]` code
has two logical qubits per block. The three measured logical operands occupy one parent
when `i=j` and two otherwise. `SharedParentCorrect` proves, for every `i,j`, that the emitted
parent-extraction width is respectively 4 or 8, the whole local protocol validates, and its
factors and final-pair record match the original source measurement. It also checks the
declared code and rejects deletion of the helper preparation. This is a universal local
source/target result for an actual high-rate code export, not a new whole-file quantum
certificate or a proof about raw parser execution.

Removed the obsolete R1 comment describing corridor requests, release/free instructions,
and an axis-erasing singleton path. Those descriptions contradicted the existing compiler;
the emitted implementation itself did not change in this increment. The review script now
regenerates/hashes the shared-parent export and builds the new proof endpoints.

Validation: all 24 new proof gates pass with only standard Lean axioms. The integration
build passed 3,983 jobs, including the earlier record, guarded-loop, composed-parametric,
bound-corpus and quantum-corpus endpoints. The full OCaml suite passes, including the new
actual-export regression. Fresh corpus compilation passes all 29 sources: all 24 positive
artifacts remain identical and all five deliberate negatives are preserved. The review
script passes PowerShell syntax checking. The separate aggregate QParam example failures
recorded above were not repaired or used as evidence of a clean repository build.

M5 is still OPEN. This increment discharges the general measurement-template and its local
resource-generation subobligations; it does not close the remaining combined compiler-context
induction. That induction must establish factor grounding and active-port/latest-record
exports across arbitrary supported calls, loops and guards, relate the actual emitted
syntax to the constructors, and derive the remaining whole-file layout, canonical-port
and physical-action checks. M1-M4 and the separate M6-M8 deliverables retain their recorded
status. In particular, the unfinished M5 coverage obligations have not been moved to M6/M8.

### M5 increment: active-port histories and context-derived factors (2026-09-08)

`CompilerContext.measurement` now derives the source factor-matching premise of the existing
measurement constructor from a combined context invariant and successful local factor
lowering. The resulting object is the existing `SourceComposition.Derivation`, so it feeds
the published replay/quantum interface. Neither a matching atom, a whole replay plan nor a
successful whole-file certificate is assumed. Positive code parameters, declaration membership,
commuting/in-range factors and incoming resource ceilings remain explicit local conditions.

The increment supplies the following independently checked components:

- `PortHistory` models actual newest-first prepared-port writes and proves agreement with
  `GuardedPreparationCursor.prepare`. A skipped preparation contributes no active writes;
  CCZ contributes all three ports. History concatenation and target-port rebasing are proved.
- `SymbolicPorts` proves lookup sound against histories containing uncertain-write barriers.
  A barrier can represent an empty skipped branch or a nonempty taken branch. A successful
  lookup cannot cross a potentially aliasing newer preparation. The comparator remains the
  conservative proof-producing subset shared with symbolic record lookup, not a refinement
  of every OCaml normalization/interval decision.
- `PortPreparation` constructs the symbolic exports and their concrete histories for every
  species, index, incoming cursor and guard outcome. Logical reservation is independent of
  that outcome. Arbitrary escaping-loop write histories admit a broad blocking barrier; this
  does not yet prove R1's complete loop-export transformation or callee-return rebasing.
- `SourceIndex` proves the reference natural-index translation, including the arithmetic
  encoding of `ifLt`, table lookup and total natural division/modulo. Runtime record-band
  values are refused. This is not a proof about OCaml machine integers or parser execution.
- `FactorCompilation` derives grounding for individual factors and lists from scalar/table
  agreement, affine data placement and active-port tracking. Data factors retain quotient
  and remainder for arbitrary positive code.k; prepared factors use the actual latest port.
- `CompilerContext` combines that scope invariant with symbolic record tracking and logical
  reservation. Preparation and record-write updates preserve the combined invariant. Its
  measurement endpoint connects the derived factors to the existing surgery constructor.

The actual parsed fixture `compiler/test/fixtures/translation/PortOverwrite.qppm` prepares
CCZ at a symbolic source index, overwrites only its middle port with Y+, measures all three,
then performs a disjoint guarded T preparation and measures the three original ports again.
The exported QEC operands are patches 0, 3 and 2 in both measurements. Lean proves the
active-port mapping for every source index and both guard outcomes, both local protocol
checks, the second source/target measurement match, and agreement of the five reserved
logical ports with the actual QEC declaration. It separately proves that the guarded port
is inactive on the skipped branch. OCaml negative controls refuse a potentially aliasing
newer preparation and a guarded overwrite requiring outcome-dependent port selection.
These are local execution proofs for the actual export, not a whole-file quantum certificate.

Validation: all 32 new proof gates pass with only standard Lean axioms. The integration
build passes 3,992 jobs, including the earlier corpus quantum/bound, composed-parametric,
guarded-loop, record-alias and shared-parent endpoints. The full OCaml suite passes. Fresh
compilation of all 29 corpus sources preserves all 24 positive artifacts and the five
deliberate negatives. The prepared-port fixture matches a fresh export by SHA256, and the
updated review script passes PowerShell syntax checking. No new clean aggregate repository
build or complete lower-to-system corpus run is claimed; the previously recorded QParam
example failures remain outside this validation.

M5 remains OPEN. Its remaining obligations are still the combined induction through
supported calls, loops and guards, connection of their emitted syntax to the derivation
constructors, and derivation of whole-file layout/canonical-port/physical-action checks.
In particular, the current local scope uses equality of scalar lookup functions; a call
scope containing additional generated target formals needs a name-aware agreement argument.
The preparation/write preservation lemmas alone do not discharge that call-scope obligation.
This increment removes local active-port and factor-grounding subobligations; it does not
relabel whole-compiler correctness as complete or transfer unfinished M5 work to M6-M8.

### M5 increment: call-name agreement and two loop soundness fixes (2026-09-08)

The overly strong scalar-agreement premise identified above now has a usable, weaker
replacement. `SourceScope` proves expression evaluation from agreement only on source free
variables, preservation under a common binding prefix and a loop binder, and insertion of
fresh generated target bindings at a call. `ScopedFactors.sound` reuses the existing factor
lowering proof with this agreement; it does not require a source value for every generated
resource-base name. Existing public theorem signatures are preserved.

`CallScopeCorrect` exercises the actual `ParametricLoopCall` OCaml export already in
`AllFixtures`. For every count and trip value it proves the result of `TargetExecution.called`,
agreement on source names, and grounding of the callee's actual emitted measurement factors.
For positive trips it also proves that the generated physical-base name differs between
the two scalar environments. Thus this example would not satisfy the old full-function
agreement premise; the new proof addresses that restriction rather than assuming it away.

Reviewing loop entry exposed two concrete counterexamples to the previous compiler behavior:

1. **Binder capture.** Prepare T at source ancilla 0, prepare Y+ at symbolic ancilla i,
   then enter a loop that rebinds i to 0. At outer i=1 the source measurement must use the
   first prepared port, but R1 resolved the old symbolic export under the new binding and
   emitted the second port. The new `qppm_scope.ml` checks lexical loop-binder freshness
   against parameters, ambient free names, program-size names and enclosing binders.
   Such shadowing is now explicitly refused with an alpha-renaming diagnostic. Sequential
   sibling loops can still reuse a binder. This is a named unsupported case, not an
   implementation of alpha-renaming or a claim that every valid shadowing source compiles.
2. **Previous-iteration overwrite.** Prepare T, then repeat a loop that measures that source
   port before replacing it with Y+. On the second iteration the source reads the newer
   port, while R1 had compiled every iteration's read against the pre-loop T port. Before
   lowering a potentially repeated loop, `loop_entry` now invalidates imported preparation
   or record bindings in namespaces the body may write, including writes exported by
   called gadgets. Local unconditional writes can establish new bindings afterward.
   Constant zero/one-trip loops and read-only namespaces keep their prior behavior.
   The analysis is conservative: a loop that needs an imported value in a potentially
   overwritten namespace may be refused until precise separation/previous-iteration
   selection is implemented. It does not fabricate a phi node or select an arbitrary writer.

`BinderCaptureSnapshot` and `LoopCarrySnapshot` retain the actual pre-fix source and target
exports as deliberate negative artifacts. Their capture-only executable mode was removed.
`LoopScopeCounterexamples` proves the differing source/emitted ports and impossibility of
the existing local execution-match certificate for both outputs. This is a proved addressing
counterexample; no separate density-matrix inequality is claimed. The current compiler refuses
both original `.qppm` fixtures. Fourteen OCaml controls cover these cases, ascending/head-first/
descending loops, record and called-gadget overwrites, ambient lower-bound capture, zero/one
trips, read-only imports, per-trip replacement and sibling-binder reuse.

`LoopEntry` proves that invalidated symbolic port and record exports are sound for arbitrary
incoming branch states, that old prepared-port lookup is refused, and that an unconditional
preparation restores tracking. This supplies a reference loop-entry invariant independently
of which previous iteration or guard outcome produced the current cursor. It does not yet
prove completeness/refinement of R1's write-effect analysis or the entire loop-context walk.

Validation: all 28 new proof gates pass with standard Lean axioms. The integration build
passes 4,000 jobs, including the actual aggregate fixtures, the earlier quantum and symbolic
bound corpora, guarded-loop, record-alias, shared-parent and prepared-port endpoints. The
full OCaml suite passes after the final compiler changes. Fresh corpus compilation passes
all 29 sources with all 24 positive artifacts byte-identical and all five deliberate negatives
preserved. A fresh aggregate export (28 original ASTs and 34 mutations) matches saved
`AllFixtures.lean` by SHA256. The updated review script passes syntax checking and includes
the new proof endpoints and OCaml regressions. No clean aggregate repository build or full
lower-to-system corpus rerun is claimed here.

M5 remains OPEN. The source-name scalar-agreement restriction is discharged, and the two
discovered loop miscompilations are prevented. Closure still requires the complete context
induction, including callee-return export rebasing and loop effect/iteration preservation,
connection of generated syntax to the derivation constructors, and derivation of whole-file
layout/canonical-port/physical-action checks. These remain M5 obligations under the existing
completion criterion; they have not been moved to M6-M8 or replaced by assumed certificates.

### M5 increment: callee-return bindings and an actual nested-call certificate (2026-09-08)

`CallSubstitution` proves simultaneous argument substitution and evaluation, including arbitrary
tables, `tableMax`, natural subtraction, division and remainder. Arguments are evaluated in the
caller before formals are installed. The reference uses the already-proved index normalizer;
it does not claim a literal refinement of the OCaml normalizer or parser.

`CallReturn` proves the two distinct return operations. Source preparation/record indices are
substituted with actual arguments. Newly allocated logical patches receive the logical base;
new record bands receive the record base. Older caller bindings keep their original addresses.
The proofs retain newest-writer order, uncertain preparation barriers and skipped record writes.
They quantify over every permitted local write history and branch, rather than assuming that
every reservation is an active prepared port.

`CallReturnContext.preservation` combines those results with the existing context invariant.
It derives the returned active-port tracking, record tracking and exact reservation from local
histories and the local reservation expression. Thus callee-return rebasing is now proved at
the context interface. The remaining syntax induction must still establish that each actual
callee body produces those histories and that its emitted summary is the reference summary.
The theorem does not assume a whole-file replay plan or the resulting caller invariant.

The new `CallReturn.qppm` regression is parsed and compiled by the actual OCaml compiler. It
prepares CCZ, writes a caller record, invokes a wrapper that invokes a preparation/measurement
gadget, then uses both old and returned records and measures the remaining source ports.
The fresh exported target keeps two gadget calls and has patches `[0,3,2]`: only the middle CCZ
port was overwritten. Its selectors are `[0,2)` for the old caller record and `[2,4)` for the
returned record. `call_return.ml` checks these fields and the retained nested call.

`CallReturnCorrect` applies the general return-history theorems to this exported artifact for
every source parameter i. It proves returned tracking, all three active ports, both record
lookups, the actual emitted selectors, final measurement factor matching and protocol validity.
`CallReturnQuantum` additionally obtains a complete common-producer certificate at i=0, with
one input qubit, four reserved logical ancillas, a five-qubit virtual physical layout and a
four-slot source register. Its `correct` theorem retains arbitrary input operators, initial
records, outcomes and sufficient fuel/budget. This finite whole-file theorem is distinct from
the universal symbolic return proof; it is not asserted for every parameter by finite testing.

The initial certificate attempt correctly refused an environment missing the declared i
parameter. The checked endpoint supplies i explicitly and retains that missing-parameter
case as a negative control. Aliased physical storage is also refused.
An additional target mutation moves the old caller's selector onto the callee's valid,
in-bounds record band. Certification refuses that wrong-source-record association too.

Validation: the integration build passes 4,006 jobs, including earlier code/rotation, guarded
loop, symbolic bound, aliasing and prepared-port endpoints. The full OCaml suite passes.
Fresh corpus compilation passes all 29 sources: all 24 positive artifacts remain byte-identical
and all five deliberate negatives are preserved. Fresh aggregate exports (28 original ASTs,
34 mutations and ten exporter/refusal controls) match saved `AllFixtures.lean` by SHA256.
The new nested-call fixture also matches its fresh export by SHA256. The review script now
regenerates, hashes and builds the new endpoints, and passes PowerShell syntax checking.
No full repository aggregate build or lower-to-system corpus rerun is claimed for this increment.
All 24 new proof gates pass with standard Lean axioms. The final negative-control addition
also passes its dependency build (3,924 jobs).

M5 remains OPEN under its original criterion. The remaining integration work is:

1. Construct the complete compiler-context induction, deriving call histories/summaries and
   loop effect/iteration preservation from accepted source syntax and compilation.
2. Connect the emitted target syntax at each constructor to the source/target derivations.
3. Derive the whole-file layout, canonical-port and physical-action checks used by coverage.

M1-M4 remain complete at their recorded interfaces. M6-M8 retain their original status and
scope; no unfinished M5 obligation is reassigned to them by this increment.

### M5 increment: source/resource traversals and delivery layout completeness (2026-09-08)

`SourceTraversal.All` follows the actual source grammar and expansion: sequence, runtime guard,
selected static branches, forward/descending loops, embedded bodies and resolved gadget calls.
Its induction derives whole-source bounds and canonical preparation checks from leaf conditions.
`SourceLeafBounds` discharges measurement, frame, rotation and preparation leaf conditions from
numeric wire bounds and successful source-site resolution. This is not a premise that the
expanded source tree already passes the whole-file checks.

`ReservationTraversal` treats physical ancillas, records, syndrome records and logical patches
as four separate namespaces. Its interval induction proves boundedness and pairwise disjointness
of the actual collected bands. Ordered sequence/iteration windows compose, and a guard reserves
its entire body even when that outcome does not execute. This does not yet prove that every
compiler call/loop summary supplies these windows; that belongs to the remaining context walk.

`InitialLogicalLayout` constructs the initial source mapping, rather than requiring a supplied
mapping and injectivity certificate. Data wire i resolves to logical coordinate i % k of parent
i / k; inactive source ancilla slots remain unbound. The local conditions are positive k and
membership of the initial data parents in the inventory. `VirtualLayout` derives the physical
inventory Boolean check from bounded, injective placement of every wire of every parent block.
It also proves extension by action operands whose parent addresses are already in the inventory.

`TraversalCoverage.complete` integrates these constructions with the existing common producer.
It removes the previous whole-source-bounds, canonical-source-check, resource-scope-check,
physical-layout-Boolean and supplied-initial-mapping premises. The actual source and target
compilation derivations, local source/reservation/placement conditions, and physical-action
validity are still inputs. No compiler-context completeness claim follows merely from this
coverage theorem.

The actual exported guarded preparation/surgery loop now uses the generic source and resource
traversals in its existing whole-file correctness proof, for every loop count. Its scope and
canonicality proofs no longer repeat an unrolled Boolean calculation. `TraversalControls` uses
the actual [[4,2,2]] code declaration to check that two logical wires sharing one parent remain
distinct, and the next wire belongs to the next parent. Missing parents are refused and unused
ancilla coordinates stay unbound. The nested-call artifact also exercises the placement invariant.

`PreparationLayoutComplete` additionally proves the preparation action check for arbitrary
code widths, placements and resource species, including CCZ. Exact band extent and inventory
membership imply distinct, in-bounds selected physical wires under `VirtualLayout.Valid`.
The proof counts all n wires of each of the arity-many blocks, not one wire per logical port.
The existing guarded-loop quantum theorem now obtains preparation checks from this general
result. Additional [[4,2,2]] controls select twelve wires for a three-block CCZ delivery and
refuse a truncated band, missing block and aliased physical wires.

M5 remains OPEN under its original criterion. The precise residual obligations are:

1. Derive call histories/summaries and loop effects/iteration invariants from accepted lowering,
   constructing the full source compiler-context derivation rather than accepting it as input.
2. Connect the emitted target constructors and continuations to that same lowering traversal,
   constructing the target expansion derivation rather than accepting a second derivation.
3. Derive observable physical-action checks from code validity and operand conditions. The new
   preparation theorem discharges the delivery-layout part, but measurement/frame/rotation
   checks still need the general placed signed-Pauli commutation/centralization argument.

Whole-file source/canonicality, resource and layout checks now have general compositional
derivations. Their local hypotheses must still be supplied by the compiler traversal. M1-M4 and
M6-M8 retain their recorded scopes; no remaining M5 requirement has been moved to a later milestone.

Validation: all 48 new proof gates pass with standard Lean axioms. The final integration build
passes 3,963 jobs, covering traversal/delivery coverage, guarded loops, nested calls, shared-parent
measurements and corpus quantum certification. The full OCaml suite passes. Fresh compilation of
all 29 corpus sources succeeds; all 24 positive artifacts remain byte-identical and all five
deliberate negative artifacts are preserved. Fresh nested/empty/loop guard exports match saved
`GuardCompositionFixtures.lean` by SHA256. The review script includes the new modules and passes
PowerShell syntax checking. The nine new Lean files pass the forbidden-proof-escape and line-width
source scan. No clean full-repository aggregate build or lower-to-system corpus rerun is claimed.

### M5 increment: general physical-action completeness and emitted continuations (2026-09-08)

The physical-action completeness gap is discharged at the existing explicit well-formedness
boundary. `AmbientCommutation` proves that injective bounded virtual placement preserves the
Pauli commutation test within one block, and that distinct blocks commute because their wire
images are disjoint. The proof counts anticommuting tensor positions; it assumes no geometry
and does not restrict the declared stabilizer rows to CSS or surface-code rows.

`LogicalCommutation` derives all compatible X/Y/Z commutation cases from the existing checked
X/Z symplectic table. Y is the actual signed product i X Z. `AddressedActionComplete.checked`
then derives the complete addressed observable-action Boolean from code validity, bounded
logical indices, operand compatibility, inventory membership and the virtual-placement invariant.
Real signs, physical commutation and centralization of every declared parent stabilizer are
conclusions. No dense-support quantum check, physical operator equality or action certificate is
assumed. Same-axis duplicate factors are retained, and incompatible axes on one logical wire
remain rejected.

`PhysicalActionRequirements` combines this result with preparation-layout completeness and
composes it over sequences and every guarded branch. `PhysicalFileCoverage.complete` removes
the remaining whole-tree physical-action-check premise from the previous coverage endpoint.
The actual guarded preparation/surgery loop now derives its entire physical action check from
these local requirements for every loop count, rather than unfolding a special one-qubit
interpretation. Its existing quantum theorem and public signatures are retained.

The new physical regressions use the actual exported [[4,2,2]] and signed five-qubit declarations.
They cover distinct logical wires sharing one parent (including Y/Z), distinct parents, duplicate
same-axis factors and every logical axis of the mixed-stabilizer five-qubit code. Incompatible
axes, missing logical indices and aliased physical blocks are refused.

`TargetContinuation` proves syntactic budget weakening and composition of decoded emitted
prefixes with their continuations, by induction through all target derivation constructors.
Internal call/loop bodies keep their trees. Attaching a suffix changes only the outer continuation;
the target spine and physical atom list append exactly, and execution composes by flatMap.
`source_sequence` connects this exact target spine to the source sequence derivation. This
supplies a missing composition operation; it is not a claim that arbitrary accepted OCaml
lowering already constructs the required prefix/body derivations.

The OCaml parametric audit now additionally exports `ParametricRotationContinuation`: a retained
loop of calls to a symbolic-rotation gadget followed by a frame instruction. This is compiled
from the audit's source AST by Rules1; the exporter does not manufacture its target. The new
source and target derivations use the continuation operation for arbitrary trip count and
exponent, including an empty loop. The source context and exact emitted suffix are checked.
`ParametricContinuationQuantum.generated` proves common-producer acceptance for this entire
exported file, and `correct` states source/target quantum correctness for arbitrary input
operators, initial records, outcomes and every sufficient fuel/budget. Its proof checks the
new suffix's physical action through the general declaration-derived theorem. The suffix adds
no reservations, so the original loop's exact allocation/record scope is retained.

M5 remains OPEN. Full closure still requires the uniform accepted-lowering construction of the
compiler-context derivation (including callee histories and loop summaries) and its connection
to emitted syntax for every supported constructor. Source and target derivations are still
inputs to `PhysicalFileCoverage.complete`. The new continuation operation and worked artifact
do not replace that remaining construction. No requirement is moved to M6-M8, and M1-M4 retain
their recorded completion status.

Validation: all 53 new proof gates pass with standard Lean axioms. The final integration build
passes 3,984 jobs, including the new whole-file quantum endpoint, the refactored guarded-loop
endpoint, physical negative controls, existing nested-loop and corpus quantum proofs. The full
OCaml suite passes, and fresh compilation of all 29 corpus sources leaves all 24 positive
artifacts byte-identical while preserving all five negatives. The expanded parametric audit
passes four original compiler ASTs, two target mutations and ten parser/R1/export refusal
controls; a fresh export matches saved `ParametricFixtures.lean` by SHA256. The review script
includes all new endpoints and passes syntax checking. All nine new Lean files pass the
proof-escape and 100-column source scans. No full-repository aggregate or lower-to-system
corpus build is claimed.

### M5 increment: automatic source and emitted-syntax derivations (2026-09-08)

`SourceDerivationProducer` now constructs `SourceComposition.Derivation` by an executable walk
of the actual source AST. It computes intermediate cursors, call-return states, loop cursor
paths and runtime-guard joins. Its iteration worker constructs both the sequence of actions
and the entry state at every offset, including zero iterations. Increasing, half-open and
descending ranges, parameter branches, embedding, gadget lookup/arity/fuel, nested runtime
guards and the optimized conditional-frame case are handled. Leaf matching uses the existing
independent atom checker. No source derivation or iteration history is an input to the worker.

`TargetDerivationProducer` independently constructs the emitted tree and its
`TargetComposition.Derivation`. It uses actual canonical-prefix recognition, including explicit
plus preparation, and the actual atomic decoder. Loop bodies, gadget argument contexts and
continuations are traversed automatically. Neither a target tree nor its derivation is an input.

`ConstructedTraversal.certify` runs the target constructor and then the source constructor
against exactly that tree. Its result supplies both derivations to
`ConstructedQuantumCoverage.complete`. That endpoint retains the previous local code, rank,
sign, operand, source-bound, allocation and layout conditions. It does not assume physical
action checks or a successful whole-file quantum check. The generated replay is proved to
erase to the independently interpreted target, preserve reservations on every branch, and
be accepted by the existing replay producer.

`AutomaticDerivations` evaluates this construction in the kernel on 35 positive cases and
21 deliberately corrupted outputs from the actual OCaml export fixtures. These tests supply
no hand-written trees, source/target derivations, callee histories or iteration cursor paths.
They include nested calls, descending loops, nested and empty guards, loop continuations,
shared-parent logical operands, CCZ/Y/T preparations, and an empty loop. They check rejection
of missing plus preparation, changed factors, wrong selectors, changed call arguments and
families, missing calls and altered loop order. These are finite regressions, not a uniform
compiler-acceptance proof; structural acceptance also does not replace physical validation.

`AutomaticQuantumCoverage` uses the constructed derivations of the real two-iteration guarded
preparation/surgery loop to discharge the whole-file quantum endpoint. Its public `correct`
theorem covers arbitrary input operators, initial source records, target outcomes, and all
sufficient syntax/call budgets. The existing general code, resource and physical-layout lemmas
supply local physical conditions; the source and target composition proofs are constructed.

The fresh corpus review found a missing resource-count footer in
`AutomaticRenaming/nested.qec`: its dedicated exporter used a different rendering convention
from the corpus exporter. The dedicated exporter now emits the same footer and the example
has been regenerated. The difference was metadata formatting, not a change to circuit semantics.

M5 remains OPEN under its original criterion. The constructors above close manual derivation
construction for checked instances. They do **not** prove that every accepted `Rules1.lower_in`
result is accepted by this construction. In particular, the symbolic compiler-context proof
must still derive the actual `lcmap`/`lamap` call summaries, loop export metadata and rebased
iteration invariants from the production lowering walk, and show that its emitted syntax
satisfies the local checks used by the constructors. A successful construction is currently
established separately for each checked instance. Calling this unconditional accepted-lowering
completeness, or moving that obligation to M6-M8, would be incorrect. M1-M4 retain their scope.

Validation: all 78 new proof gates pass with standard Lean axioms. The integration build passes
3,979 jobs, including automatic derivations, the automatic quantum example, parametric loop/call
continuations, nested-call quantum certification and corpus quantum coverage. The full OCaml
suite passes. Fresh compilation of all 30 corpus sources succeeds; all 25 positive artifacts
match regeneration and the five deliberate negative artifacts are preserved. Fresh main and
parametric exports match their saved Lean fixtures by SHA256. The review script includes the
new endpoints and passes PowerShell syntax checking. No clean full-repository aggregate build
or full lower-to-system corpus rerun is claimed.

### M5 increment: loop-summary ordering counterexample and affine lookup (2026-09-08)

Reviewing the actual `Rules1.lift_exports` found a counterexample to unconditional acceptance
completeness. A two-trip body measuring `Z data[0] -> c[i]` then `Z data[1] -> c[i+1]`, followed
by an escaping `when c[1]`, was accepted but selected target record band `[2,4)`. Execution
writes that source slot again in the second trip at `[4,6)`. The old summary orders write
sites before iterations, whereas execution orders iterations before write sites. Existing
single-site affine inversion and pointwise index-separation proofs did not justify exchanging
those orders. This was a compiler bug, not just a missing Lean theorem.

The pre-fix actual OCaml source/target export is frozen as `LoopRecordOrderSnapshot.lean`.
`LoopRecordOrder` proves its latest-writer discrepancy in the kernel, rejects it with the
automatic source/emission construction, and accepts the same source with only the target
selector corrected. `LoopRecordQuantum` proves that the old target decodes but fails whole-file
quantum certification. Its one-selector repair is quantum-certified for arbitrary input
operators, source records, target outcomes and all sufficient budgets. The fresh compiler's
same-trip-overwrite example is also quantum-certified.

`Rules1.lift_exports` now marks an escaping summary unsupported when an earlier body site
could supersede it in a different iteration. Equal injective source expressions are safe;
distinct expressions need independent range separation. The range query carries the binder
on both the export and read context, preventing the ordinary pointwise `i <> i+1` shortcut
from being mistaken for separation across iterations. A one-trip loop requires no such
ordering restriction. Uncertain summaries remain barriers in the caller, including through
gadget-return substitution. This is a conservative refusal, not a last-iteration phi lowering.
Programs that use these records only within the body remain supported.

The new formal components are:

- `LoopRecordSummary`: defines execution-order and site-grouped histories; proves lookup
  equivalence when different iterations cannot share a source key; allows arbitrary same-trip
  overwrites and optional writes; proves single-trip safety without a separation premise.
- `AffineLoopSummary`: checks positive affine strides and pairwise equal-expression,
  register-separation or interval-separation conditions and derives that ordering invariant.
  Target bands and guard outcomes are arbitrary; histories are generated from the entries.
- `AffineLoopLookup`: computes the inverse trip index, checks membership, refuses an uncertain
  hit, and proves a successful selector denotes the actual latest execution-order write.
- `AffineLoopReturn`: rebases the generated new record bands into any caller store and proves
  that a successful miss preserves the caller's older binding.

The examples include uniform selector and caller-return theorems for arbitrary trip counts,
selected in-range iterations, record bases and prior caller stores. They also check guarded
and crossed-summary refusals. No iteration histories or per-site latest-writer theorems are
inputs to the affine resolver's soundness theorem.

M5 remains OPEN under the original criterion. The affine rules are now sound at evaluated
coefficient/bound interfaces, and the concrete ordering bug is fixed. The full production
lowering induction must still construct and connect those entries from actual symbolic
`lcmap`/`lamap`, normalization, call substitution, loop effects and emitted instructions for
every supported constructor. The new local resolver is not the full OCaml compiler, and its
acceptance cannot silently replace the missing production-lowering implication. M1-M4 and
M6-M8 retain their recorded scopes.

Validation: all 44 new proof gates pass with standard Lean axioms. The final integration build
passes 3,987 jobs, covering the new loop/lookup/return/quantum proofs and existing automatic,
parametric-continuation and corpus quantum endpoints. The full OCaml test suite passes,
including three new ambiguity refusals and four exact-selector controls. Fresh compilation of
all 30 corpus sources succeeds; all 25 positive artifacts remain byte-identical and all five
negative controls are preserved. Fresh main, parametric and loop-order exports match their
saved Lean fixtures by SHA256. The repeatable review script regenerates/checks the positive
loop-order fixture, preserves the frozen negative snapshot and builds the new quantum endpoint;
its PowerShell syntax check passes. All six hand-written Lean modules pass the proof-escape
and 100-column source scans. No clean whole-repository aggregate or full lower-to-system corpus
build is claimed.

### M5 increment: inferred effects and opaque recursive records (2026-09-08)

This increment closes the source-effect premise used to decide which imported bindings can
survive a loop or call. `SourceEffects.sound` performs induction over every constructor of
`SourceComposition.Derivation`, including all loop orders, nested guards, parameter choices,
embedding and actual gadget lookup. Its conclusion covers every output branch. It preserves
unwritten record namespaces and active preparation ports; it deliberately does not equate
reservation with active allocation. Full record-store equality is claimed only when neither
record namespace is written, since the shared used-pair list changes on either kind of write.

`EffectInference.infer` computes a Boolean gadget-effect table and checks that each gadget's
entry covers its body's effects. The proof establishes soundness at every finite call depth,
including recursion, independently of the fixed-point search budget. An insufficient search
falls back to permitting all writes. `inferred_sound` takes no effect certificate or callee
history; `constructed_sound` obtains the composition derivation from the existing constructor.
The production compiler now uses the corresponding `Qppm_effects` analysis on the normalized
source, rather than guessing call effects from partially constructed `lcmap`/`lamap`. The body
analysis conservatively includes effects of both parameter branches and of nested loops even
when their bounds later evaluate to zero; this can cause conservative refusals. The enclosing
loop's existing zero/single-trip exemption is retained.

The review found two actual accepted-output counterexamples:

- A recursive gadget measures `c[0]`, then loops over a guard on `c[0]` followed by a recursive
  call. The old loop-entry query treated the recursive stub's empty record export list as
  absence of writes. The second iteration therefore read the ancestor's old measurement.
- A recursive gadget measures `c[0]`, conditionally calls itself, then guards a frame on `c[0]`.
  Even without a loop, the stub exported no record barrier, allowing lookup to reuse the
  ancestor's measurement after the child had overwritten it.

`RecursiveEffectSnapshot` was emitted by an isolated compiler copy with the previous loop
query restored; `RecursiveReturnEffectSnapshot` was emitted by the production compiler before
the record-barrier repair. Both temporary snapshot exporters were removed. The saved files
are deliberate negative artifacts, not targets for regeneration. They decode successfully
and fail automatic source/target correspondence; their whole-file quantum checks also refuse.

Recursive stubs now export an opaque barrier for each source record namespace that inference
marks writable. An opaque export cannot be skipped by index-separation reasoning: its dummy
metadata does not name a usable source slot or target band. The barrier survives call
substitution, return rebasing and parameter-condition joins. A newer definite measurement
can restore a usable binding. The compiler retains the original refusal reason across a
parameter join. The regression suite exercises both refusals, fresh-write recovery, distant
indices, distinct registers, mutual recursion and safe fallback from an insufficient search.

`EffectLoopEntry` derives port tracking and selector preservation from the inferred effects
and an entry invariant, without intermediate-cursor equality assumptions. `OpaqueRecords`
proves namespace barriers preserve the same safety rule through return rebasing and permit
newer definite writes. `EffectContexts` checks the actual positive and negative artifacts and
proves preservation for arbitrary loop bounds. `EffectQuantum` certifies the actual positive
preparation/measurement/loop/call file and connects it to quantum execution for arbitrary input
operators, initial source records, target outcomes and sufficient budgets.

M5 remains OPEN under its unchanged criterion. These proofs close effect inference and
effect-directed preservation, not the full production lowering induction. The remaining work
is still to construct the symbolic call/loop exports and their histories from the complete
lowering walk, prove its scope/substitution/rebasing invariants together, and derive the
source and emitted-syntax derivations uniformly for accepted outputs. A checked individual
construction is not a replacement for that implication. M1-M4 and M6-M8 retain their scope.

Validation: all 59 new proof gates pass using only standard Lean axioms. The integration build
passes 4,011 jobs, including both new counterexamples, the new quantum endpoint, loop-record
ordering, automatic derivations/quantum coverage, parametric continuations and corpus quantum
coverage. The final OCaml test suite passes. Fresh compilation of all 30 corpus sources passes;
all 25 positive artifacts are byte-identical and all five deliberate negatives are preserved.
Fresh main, parametric and effect-loop Lean exports match their saved fixtures by SHA256.
The six handwritten Lean modules pass the proof-escape and 100-column scans; the final
line-wrap-only edit to `EffectLoopEntry` was checked separately. The review script regenerates
the positive effect-loop fixture, checks its hash, builds the new quantum endpoint and passes
PowerShell syntax checking. No clean full-repository aggregate or full lower-to-system corpus
build is claimed.

### M5 increment: constructed local lowering and exact emitted decoding (2026-09-09)

`LocalLowering.lower` is an executable reference walk that constructs instructions, allocation
cursors, prepared-port exports and latest-record exports. It accepts nop, arbitrary nesting
of sequences, T/CCZ/Y preparation, ordinary and Pauli-product measurements, frames and
record-guarded frames. Calls, loops, general guards, parameter choices, embedding and symbolic
rotations are explicitly unsupported in this walk. Production OCaml support is unchanged.

`LocalLowering.compilation` derives both a `SourceComposition.Derivation` and a
`TargetComposition.Derivation` from successful reference lowering. It also constructs every
intermediate cursor and proves the final compiler invariant. Neither a supplied target file,
history, replay plan, intermediate invariant nor decoding-success certificate is an input.
The target derivation consumes the exact generated instruction list and obtains a syntax
budget from its length in emitted items. The theorem remains conditional on positive code
parameters, the entry invariant, declared merged types, commuting operands and logical bounds;
these are local code/operand obligations, not a whole-program correspondence premise.

The joint invariant tracks reservations, active ports, newest records, prior resource floors
and record freshness separately. Measurements emit the eight-instruction protocol, including
explicit plus preparation, merge, parent extraction, both decoders and split. Logical resource
delivery states the species and exact allocated band. `ZeroFrame` proves that the interpreter's
explicit zero-offset expressions preserve evaluated factors, distinct parents, logical bounds
and canonical protocol validity. Merged block names must differ from the logical resource
family; the example proves this namespace condition for every generated serial number.

Testing the walk against a real source exposed an incompleteness in the Lean symbolic lookup:
it did not compare nested literal offsets such as `(i + 1) + 1` with `i + 2`. The existing
`SymbolicRecordLookup.offset` now recursively collects those offsets and canonicalizes literal
bases. Its unchanged semantic theorem is proved by induction. Comparison still returns
unknown when it cannot establish equality or disjointness; no arithmetic assumption is added.

`LocalSequenceFixture` is exported from the actual OCaml parser and compiler. It partially
overwrites a CCZ resource, reads the surviving ports, writes both `c` and `m`, overwrites `c[0]`
and guards a frame on its newest result. The reference construction is proved for every
source index parameter and every call-fuel value, with a proved entry invariant and no
intermediate-history inputs. The OCaml regression checks concrete port and record selections.
The separate actual-output quantum certificate is checked at source index zero and proves
execution correspondence for arbitrary input operators, initial classical stores, target
outcomes and sufficient budgets. Missing-plus and stale-selector mutations are refused.

The corpus audit found 14 positive QEC artifacts stale relative to the current compiler's
common-addend normalization. All changes were confined to extraction and syndrome-decode
bounds. Those artifacts and the affected `CorpusParametricFixtures` export were regenerated;
the five deliberately incorrect corpus controls were preserved. Main and parametric fixtures
were freshly exported and already matched. The repeatable review script now regenerates and
hash-checks the local sequence fixture and builds its quantum endpoint.

M5 remains OPEN under its original criterion. This closes construction for the supported
reference **local sequential fragment**, including its exact emitted-syntax connection. It
does not prove that every accepted OCaml output is produced by this reference walk. The next
required work is to extend this same constructed-state induction through retained control flow
and gadget calls, using the proved effect, scoped-binding and affine-loop rules; connect the
production normalization/substitution/export conventions; and derive whole-file declarations
and resource checks. These obligations are not moved to M6-M8. M1-M4 and M6-M8 retain their
recorded scopes. No claim that all QEC files, arbitrary user-written QEC, or the complete
OCaml/parser pipeline are now verified is made.

Validation: all 41 new proof gates pass using only standard Lean axioms, and the existing
symbolic comparison/soundness gates pass after the offset repair. The integration build passes
4,024 jobs, covering the new construction and quantum endpoint, effect/recursive-record and
loop-order controls, automatic derivations and quantum coverage, parametric continuations,
the regenerated corpus quantum endpoint, and the existing common-addend cancellation proofs.
The full OCaml test suite passes, including the new local-sequence regression. All 30 corpus
sources compile; all 25 positive QEC artifacts match fresh output and all five deliberate
negative artifacts remain untouched. Fresh main, parametric, corpus and local-sequence Lean
exports match their saved fixtures by SHA256. The eight new handwritten Lean modules pass
proof-escape and 100-column scans, and the updated review script parses successfully. No clean
full-repository aggregate or full lower-to-system corpus build is claimed.

### M5 increment: generated local file declarations and allocation checks (2026-09-09)

`LocalLowering.resource_windows` derives bounded, pairwise-disjoint physical, record,
syndrome and logical-ancilla bands directly from successful reference lowering. Its source
induction threads the actual intermediate allocation states; it takes no allocation history
or per-step window proofs. `bands_checked` then proves all four final capacity checks.
This is a prerequisite for extending lowering through guards, whose skipped paths must still
reserve their allocation bands. No new guard or loop lowering case is claimed here.

`Result.file` constructs the code declaration, deduplicated merged-type declarations, two
family declarations, program body and allocation headers. `generated_header` proves the
actual header validator accepts from source metadata, code selection, positive code parameters
and index agreement. `source_data` derives the source-bound check from numerical bounds on
the source operands. `file_correct` combines these with the constructed source and emitted
derivations. Successful header, replay, declaration membership and global resource checks are
no longer theorem inputs for this standalone local fragment.

`FileReceipt.structural_complete` connects this construction to `DynamicFileStructure.certify`.
Its remaining physical premises are code validity, signed consistency, rank, virtual placement
validity and per-action physical checks. It derives replay and emitted expansion from the
lowering receipt. This is a structural completeness theorem; it does not remove the code and
physical-interpretation obligations or replace the quantum endpoint. The file's unprinted
`ftotals.tQubits` uses a declared-block ceiling, whereas production records a touched-patch
statistic. Neither field is used by these whole-file scope/execution checks; literal metadata
refinement is not asserted.

`LocalFile` applies the construction to the real OCaml-parsed CCZ-overwrite source for every
source index and fuel. The generated capacities are 9 physical ancillas, 6 record bits and 4
logical ancilla blocks. All four generated band lists agree with the actual OCaml output for
every source index. Reducing any of these three capacities is rejected. `LocalFileStructure`
uses the general completeness theorem to derive structural acceptance for all source indices,
fuel values and loop budgets, using the already certified code and physical layout.

`LocalSharedParent` additionally exercises the actual custom [[4,2,2]] source. The allocation
window theorem is instantiated uniformly in both parameters. Shared-parent and distinct-parent
instances match the actual output and pass whole-file scope: their physical/syndrome demands
are 9/4 and 13/8 respectively. A four-bit classical header with distinct parents is rejected:
the record demand fits, but the eight-bit syndrome demand does not. These finite instances
complement the existing uniform parent-width and protocol theorems.

M5 remains OPEN. Whole-file construction is now proved for the reference local sequential
fragment. The remaining M5 work is still the same constructed-state induction for retained
control flow and gadget calls, and refinement of production normalization, substitution,
scoped exports and emission conventions. Neither instance-level agreement nor automatic
translation validation proves that every accepted OCaml output is produced by the reference
walk. M1-M4 and M6-M8 retain their recorded scopes, including the parser/export trust boundary.

Validation: all 42 new proof gates pass using only standard Lean axioms. The final integration
build passes 4,024 jobs, including the new local file and shared-parent proofs, the existing
actual-output quantum endpoint, effect and loop-record coverage, automatic quantum coverage,
parametric continuations and corpus surface proofs. The full OCaml test suite passes. Fresh
compilation accepts all 30 corpus sources, with all 25 positive artifacts byte-identical and
all five deliberate negative controls preserved. Fresh local-sequence and shared-parent Lean
exports match the saved fixtures by SHA256. The eight new handwritten modules pass proof-escape
and 100-column scans; the updated review script parses successfully and builds both new
example endpoints. No clean full-repository aggregate or full lower-to-system build is claimed.

### M5 increment: constructed retained guard and continuation (2026-09-09)

`GuardExports` proves the production guard join's prefix discipline: only newly introduced
port and record exports become uncertain. On the taken branch their actual histories remain
valid after weakening. On the skipped branch they represent empty histories. Older exports
remain available unless a new possible write shadows them; the compiler does not discard all
bindings or assume that a reserved ancilla is active.

`LocalLowering.growth` constructs the new export prefixes and proves the exact reservation
increment from accepted local lowering. `Invariant.close_taken` and `close_skipped` combine
these facts with the previously proved allocation windows. Both outcomes satisfy the same
joined compiler invariant and final allocation cursors, while their active ports and record
stores can differ. These conclusions do not take branch write histories as inputs.

`GuardLowering.lower` resolves the incoming selector before compiling its body, emits a
retained guard around the full generated program, and closes the export prefix. `correct`
constructs the source derivation and both exit invariants from acceptance. `target_derivation`
constructs the exact emitted-syntax derivation and its length-based budget. `resource_windows`
derives the guard's statically reserved bands. `lowerThen` and `correct_then` additionally
compile a local continuation against that generated join, deriving its source correspondence
and final invariant. `then_target_derivation` constructs the combined emitted decoding proof.
The remaining premises are the entry invariant and local code/operand conditions.

`ConstructedGuard` uses the actual OCaml guarded-preparation fixture: measure data, conditionally
prepare Y, then unconditionally prepare and measure a fresh T ancilla. Its entry, initial
lowering, guard/continuation lowering, and source/emitted derivations are checked for every
fuel value. The guarded block reserves one logical slot; the continuation starts at the next
slot on both branches. The uncertain guarded port is refused while the untouched old record
remains usable. A guarded record-overwrite control resolves its entry selector to [0,2),
allocates the new result through 4, and rejects an unconditional read of the uncertain result.
The constructed resource bands agree with the actual OCaml output.

`ConstructedGuardQuantum` independently certifies both the actual OCaml output and the generated
reference body. The actual-output theorem quantifies over arbitrary input operators, initial
classical stores, target outcomes and sufficient budgets/fuel. Removing the guard wrapper and
executing its preparation unconditionally is rejected against the unchanged source.

M5 remains OPEN. The new executable extension handles a retained guard whose body and
continuation are accepted by the local sequential walk. It is not a general recursive
control-flow compiler: general nested guards, loops and gadget calls still require integration
into the constructed-state induction. The wrapper retains even a frame-only body, whereas
production specializes that case to a conditional-frame instruction. No universal literal
OCaml/reference refinement is claimed. Production normalization, substitution, scoped exports
and emitted conventions remain M5 obligations. M1-M4 and M6-M8 retain their recorded scopes.

Validation: all 45 new proof gates pass using only standard Lean axioms. The final integration
build passes 4,043 jobs, including the new guard quantum endpoint, existing guarded-overwrite
quantum regression, local file construction, shared-parent checks, effect and loop-record
coverage, automatic quantum coverage, parametric continuations and corpus surface proofs.
The full OCaml test suite passes. Fresh artifact compilation matches all seven saved
source/target pairs and their associated AST export. All 30 corpus sources compile; all 25
positive artifacts match and all five deliberate negatives are preserved. The six new Lean
modules pass proof-escape and 100-column scans. The review script parses and includes the new
quantum endpoint. No clean full-repository aggregate or full lower-to-system build is claimed.

### M5 increment: recursive guarded file construction (2026-09-09)

`HierarchicalLowering.lower` extends the local executable walk through arbitrary sequences and
nested runtime guards. It threads the generated compiler state through each sequence, resolves
selectors before entering guard bodies, and constructs each guard's export join. Local conditional
frames retain their existing specialization. The output preserves the full guard hierarchy;
it does not unroll loops or use a witness valuation to choose a runtime branch.

`derive` constructs the lowering derivation from successful execution. `Lowered.safety` derives
export-prefix growth, exact reserved logical capacity and all four allocation windows by one
induction. `Lowered.correct` constructs the source derivation and both branch-exit invariants.
Taken and skipped branches share reserved allocation bands while maintaining different active
ports and record histories. No per-branch history or intermediate compiler invariant is supplied.
`Output.decoding` constructs the exact emitted-program derivation with a computed syntax budget,
for every call-fuel value. This generalizes the preceding single-guard/local-continuation result.

`HierarchicalFile.file_correct` constructs declarations, headers and whole-file scope checks for
the generated hierarchical program. `FileReceipt.structural_complete` connects that receipt to
the structural certifier. `FileReceipt.quantum_complete` additionally derives whole-file quantum
acceptance from local code/rank/sign, source-bound and virtual-layout requirements. Source/target
matching, target decoding, global scope success and initial logical mapping are conclusions;
they are not certificate-success assumptions. The generic theorems quantify over environments,
entry invariants and local well-formedness conditions, without fixing a witness parameter value.

The `HierarchicalFile` example consumes the complete parsed OCaml `GuardComposition.Nested`
source. It constructs every intermediate context automatically, including the two nested guard
joins. The resulting file reserves six physical ancillas, four classical bits and two logical
slots. The conditionally overwritten source port is unavailable after the join, while the older
selector records remain available at [0,2) and [2,4). The actual and generated outputs have equal
four-namespace allocation bands and equal guard/sequence structure with equal selectors.
Their protocol syntax is not literally equal: for example, the first check-ancilla offset is
represented as `0 + 1` in the actual execution view and `0 + (0 + 1)` in the reference view.
No universal raw-syntax refinement follows from these example comparisons.

`HierarchicalQuantum` independently checks the actual and generated files with the common quantum
producer, rejects removing the outer guard, and connects the actual output to source quantum
execution for arbitrary inputs, stores, outcomes and sufficient budgets/fuel. The constructive
coverage endpoint is also exercised using local source and physical requirements, without
assuming successful certification of the generated file.

M5 remains OPEN. The completed increment closes arbitrary sequence/nested-guard construction,
including whole-file checks and exact decoding of the reference emission. Remaining construction
cases are symbolic choices, embeddings, rotations, loops and gadget calls; the existing proofs
for those interfaces still need integration into the accepted-lowering induction. In particular,
loop/call summaries, scope rebasing and normalization must be derived uniformly from the actual
lowering conventions. The actual empty-guard fixture contains a parameter-language conditional
and is not silently counted as covered by this reference walk. Production-to-reference refinement
and the previously recorded M1-M4/M6-M8 boundaries are unchanged. These are the existing completion
criteria, not new milestones.

Validation: all 42 new proof gates pass using only standard Lean axioms. The final targeted
integration build passes 4,058 jobs, including hierarchical quantum coverage, raw guarded-overwrite
correctness, local file construction, shared-parent checks, loop-record and call-return quantum
proofs, effect coverage, automatic coverage, parametric continuations and corpus surface proofs.
The full OCaml test suite passes. Fresh guard exports match the saved fixtures by SHA256; all seven
artifact source/target pairs and their associated actual AST export match fresh compilation.
All 30 corpus sources compile, all 25 positive artifacts match and all five deliberate negative
controls remain unchanged. All nine new handwritten modules pass proof-escape and 100-column
scans. The review script parses and includes the new endpoint. No clean full-repository aggregate,
full lower-to-system build, universal OCaml refinement or M5 completion is claimed.

### M5 increment: constructed embeddings and allocation-gap replay (2026-09-09)

`HierarchicalLowering.lower` now recursively handles embeddings. `EmbeddedContext` transports
the compiler invariant into the shifted placement and restores the caller's placement on exit.
The exit proof obtains an incoming cursor from the generated replay, rather than assuming an
extra entry witness. Preparation exports and record histories survive the embedding. Nested
offsets affect data factors only; virtual ancilla destinations keep their existing interpretation.
`LocalLowering.DataWithin.embedded` proves source bounds for embedded operands, including the
successful-placement case where the two context representations have different error indices.
The accepted-lowering induction, allocation safety, source correspondence, emitted decoding and
whole-file construction all include this case.

`EmbeddedScope.qppm` is compiled and exported by the actual OCaml compiler. It combines nested
symbolic embeddings, guarded preparation, an outer data measurement and use of an ancilla
prepared inside the embedding. The reference whole-file construction holds for every offset.
Both the actual and reference files independently pass quantum certification at offset 2; the
actual quantum endpoint quantifies over inputs, stores, outcomes and sufficient fuel/budgets.
Removing the source embeddings while keeping the emitted target is rejected.

Review also found a concrete coverage limitation in consecutive-allocation replay. Production
parameter choices reserve both arms; the selected arm and its continuation can therefore leave
unused slots. `ParameterGap.qppm` demonstrates both cases: at n=0, slot 1 is unused before the
continuation allocates slot 2; at n=1, the first executed preparation starts at slot 1. The old
matcher rejects both actual outputs. This is a proof-coverage limitation for this fixture, not
a demonstrated compiler semantic error.

`SparseReplay` and its producer admit monotone administrative reservation advances before
the unchanged exact atom matcher. Species, band length, source destination, latest record
writer and observables are still independently matched. Backward or overlapping allocation
cannot be justified by subtracting the cursor from a smaller band start. Guard skipping
advances past the maximum prepared endpoint while retaining inactive ports and old records.
`Plan.erases` proves exact physical execution; `Plan.correct` proves source simulation.
`SparseReplayQuantum` derives all local quantum laws and intermediate cursor layouts from
finite source/action checks, a valid initial cursor, a certified code and a physical layout.
These generic results quantify over arbitrary code and action trees. Existing consecutive
replay APIs and their exact reservation-count theorems are preserved.

The actual `ParameterGap` file passes independent header, scope, action, source-bound, code and
layout checks at n=0 and n=1. Its generated replay binds the continuation destination to slot 2
and ends at reservation boundary 3. Quantum correspondence holds for every compatible initial
physical state and initial classical store, and all sufficient interpreter budgets/fuel.
Reused allocation bands, wrong magic-state species and wrong band lengths are rejected. A
runtime-guard wrapper additionally checks taken/skipped cursor states: both reserve through 3,
while only the taken branch activates the continuation port and overwrites its record.

M5 remains OPEN. Embedding construction is now integrated, but general parameter choices,
rotations, loops and gadget calls still need their compiler-context histories, summaries and
emitted derivations constructed uniformly from accepted lowering. Sparse replay closes the
identified allocation-gap matching/quantum-composition limitation; it is not yet the replay
backend of the hierarchical compiler receipt or the common whole-file producer. The two
ParameterGap valuations are explicit regressions, not a proof for all natural-number parameter
values or all compiled programs. Loop pitch padding, call rebasing and normalization still
need the uniform construction already required by M5. M1-M4 and M6-M8 keep their recorded scope;
in particular, no parser/OCaml implementation refinement follows from exported AST tests.

Validation: all 47 new proof gates pass with standard Lean axioms only (45 in the seven new
handwritten modules, plus embedded data bounds and output-tree invariance in existing modules).
The final targeted integration build passes 4,066 jobs, including both new example endpoints,
nested guards, raw guarded-overwrite correctness, local file construction, shared-parent checks,
loop-record and call-return quantum proofs, effect coverage, automatic quantum coverage,
parametric continuations and corpus surface proofs. The full OCaml test suite passes, including
the new embedding and parameter-gap export regressions. Fresh exports of both new fixtures and
the paired parameter-gap QEC bytes match by SHA256. All seven artifact source/target pairs and
their associated AST export match fresh compilation. All 30 corpus sources compile: all 25
positive artifacts match and the five negative controls remain unchanged. The touched Lean
sources pass proof-escape and 100-column scans; the updated review script parses and includes
fresh export/hash checks and both new endpoints. No clean full-repository aggregate or full
lower-to-system build is claimed.

### M5 increment: common sparse receipts and constructed loop pitches (2026-09-09)

`FileQuantum.certify` now produces whole-file quantum receipts for both consecutive and sparse
logical allocation. The structural receipt, generated quantum execution, encoded input theorem,
record-event weights and sufficient-fuel laws use `FileStructure`, `FileExecution` and `FileFuel`.
The common producer first preserves the existing consecutive producer and then tries sparse
matching. `dense_complete` proves that every earlier accepted file remains accepted;
`ofDense_encoder` and `ofDense_execution` preserve the original encoder and replay execution.
The existing receipt APIs and exact consecutive reservation-count theorems are unchanged.
`HierarchicalCoverage.FileReceipt.common_quantum_complete` connects constructed hierarchical
compiler receipts to the common producer. The actual examples reject corrupted magic delivery
and a missing source embedding through that producer.

`ParameterGapUniform.correct` closes the previous fixture's restriction to n=0 and n=1. It
certifies the actual OCaml source and target for every natural n. A compositional target
syntax derivation decodes the retained complementary loops. Source expansion, header, source
bounds, scope, action checks and sparse matching are proved uniformly. Complete encoded-input
quantum correspondence then holds for arbitrary initial classical stores, physical outcomes
and all sufficient interpreter budgets/fuel. This result does not assume successful whole-file
certification and does not enumerate a finite collection of parameter environments.

`SparseReplay.Derivation` describes the canonical reservation convention actually implemented
by the sparse producer. Its completeness theorem derives executable acceptance from exact
local matching, sequencing and retained guard matching. The nonempty incoming cursor condition
is explicit. This is deliberately different from completeness for every semantic `Plan`:
arbitrary administrative advances in a semantic plan need not be chosen by the executable
producer. The canonical derivation retains all atom checks and the guard's exact ceiling rule.

`SparsePreparationLoop.constructed` generates the entire preparation-loop cursor history from
an initial cursor, allocation base, pitch, per-iteration offset, species and source destination.
Its premises are positive logical code dimension, the entry reservation bound and each
preparation fitting inside the pitch. No supplied cursor path, intermediate quantum model or
successful replay check is required. It covers every natural trip count, including zero.
The continuation theorem places the next preparation at base + count * pitch, accounting for
unused slots in the final iteration. Canonical sparse coverage derives producer acceptance.
The separate range composition theorem can compose already-derived nested body histories;
that theorem alone is not automatic construction of arbitrary loop bodies.

The actual OCaml `LoopGap.qppm` fixture retains an outer loop and complementary parameter-arm
loops. It reserves two logical slots per trip: trip zero prepares T in the first slot, later
trips prepare Y in the second. The continuation prepares T at 2*n and measures that source
port. Whole-file quantum certification passes at n=0,1,2,3, with exact continuation reservation
and binding checks and rejected magic-delivery mutations. A separate all-count theorem
instantiates the generic preparation-loop construction with this offset/species pattern.
The latter is a theorem about the interpreted preparation loop; uniform decoding and
whole-file construction for this actual loop fixture are not silently inferred from the four
whole-file tests. The export remains exact compiler data and retains the emitted QEC text.

M5 remains OPEN. These results close common whole-file support for sparse allocations and
construct cursor histories for preparation loops with pitch padding. The remaining accepted
hierarchical lowering cases are general parameter choices, rotations, arbitrary loop bodies
and gadget calls. Their compiler-context histories, scope/record summaries, rebasing and
emitted-syntax derivations must still be generated uniformly and integrated into the whole-file
construction. In particular, the hierarchical walk still constructs consecutive replay plans;
its compatibility connection to the new producer does not implement sparse branches inside
that induction. M1-M4 and M6-M8 retain their recorded boundaries. No universal OCaml/parser
refinement, clean full-repository aggregate or full lower-to-system build is claimed.

Validation: all 58 new proof gates pass with standard Lean axioms only. The combined targeted
integration build passes 4,076 jobs, including common sparse receipts, both allocation-gap
fixtures, hierarchical construction, raw guarded-overwrite correctness, shared-parent layouts,
loop-record and call-return quantum proofs, effect coverage, automatic coverage, parametric
continuations and corpus surface proofs. The full OCaml test suite passes with the new LoopGap
export regression. Fresh LoopGap AST and QEC text match their saved artifacts by SHA256. All
seven artifact source/target pairs and their associated AST export match fresh compilation.
All 30 corpus sources compile; the 25 positive artifacts match and the five negative controls
remain unchanged. The new handwritten sources pass proof-escape and 100-column scans, and the
updated review script parses and includes LoopGap regeneration, exact hash checks and its Lean
endpoint. The existing M1-M4/M6-M8 scope and aggregate-build limitations above are unchanged.

### M5 increment: rotations in the accepted lowering induction (2026-09-09)

The reference local compiler now lowers `ppmRot`. The hierarchical compiler therefore includes
rotations inside its existing sequence, embedding and retained-guard cases. Successful lowering
constructs the source-index translations, addressed Pauli factors, target rotation instruction,
intermediate compiler contexts, resource windows and source matching. The existing public
correctness, growth, reservation and whole-file theorem signatures are preserved. Rotation
workspace advances the physical and record allocation cursors; active prepared ports, logical
reservation and source record writers are unchanged. A guarded rotation still reserves its
workspace on the skipped branch, so the following measurement starts after that workspace.

`LocalRotationMatch.rotation_match` proves the independent rotation match from accepted local
lowering and source/code operand conditions. It preserves sign, exponent, magic cost, complete
axis and code rounds. Source band ordering and pairwise axis commutation remain explicit local
well-formedness conditions; the emitted commutation flag is not a proof premise. The reference
band constructor uses lower + (upper - lower) so its resource window is ordered for every
internal operation. `rotation_band_translation` proves equality with OCaml's translation of
both source endpoints whenever the source band is ordered. This is equality of evaluated bands,
not a claim of universal raw-syntax or OCaml implementation refinement.

The new actual OCaml `RotationContext.qppm` fixture includes a data measurement, T preparation,
a negative symbolic rotation on the prepared port, a positive symbolic rotation and Y
preparation inside a runtime guard, then a continuation measurement. The source rotation
workspaces have nonzero lower endpoints. Actual and generated physical/record/logical bands
agree for every exponent: the continuation starts at physical 9 and record 11; total capacities
are physical 12, classical 13 and two logical ancillas. Source operand bounds include rotation
axes, so a data operand cannot disappear from the generated file's scope check.

M5 remains OPEN. This increment integrates the rotation constructor into the existing accepted
hierarchical induction. The remaining construction cases are general parameter choices,
arbitrary loop bodies and gadget calls, including their sparse joins, scope/record summaries,
rebasing and emitted-syntax derivations. The previous sparse replay and preparation-loop
construction results remain available, but sparse parameter branches have not been inserted
into the existing exact-reservation induction. The fixed M1-M4 and M6-M8 boundaries are unchanged.

`RotationContext.constructed` builds the complete file receipt for every natural exponent and
interpreter fuel. `quantum_constructed` derives common quantum-producer acceptance for every
exponent, fuel and loop budget, from source bounds, code/rank/sign and virtual layout facts.
It assumes neither a supplied lowering history nor successful whole-file certification.
The actual OCaml file separately passes whole-file quantum certification at exponents 0–3;
its encoded-input correctness theorem quantifies over arbitrary input density matrices,
classical stores, target outcomes and sufficient interpreter budgets/fuel. Changing either
the exponent or the ancillary workspace width is rejected at every tested exponent. The
uniform generated-file proof and all-exponent band comparison do not turn these finite actual
file checks into a universal OCaml/parser refinement theorem.

Validation: all 19 new proof gates and all 82 gates in the twelve edited handwritten modules
pass with standard Lean axioms only. The final combined build passes 4,333 jobs, including
rotation instrument/mutation controls, constructed local and hierarchical files, common sparse
receipts, allocation-gap examples, embeddings, shared-parent layouts, guarded overwrite,
loop-record/call-return quantum results and parametric corpus proofs. The full OCaml test suite
passes with the new rotation-context export regression. Fresh RotationContext AST and QEC text
match their saved artifacts by SHA256. All seven artifact pairs and associated AST exports
match, and all 30 corpus sources compile: 25 positive artifacts match and five negative controls
remain unchanged. Handwritten sources pass 100-column, whitespace and proof-escape scans. The
review script parses and includes fixture regeneration/hash checks and the new Lean endpoint.
No clean full-repository aggregate, full lower-to-system build or M5 completion is claimed.

### M5 progress: uniform actual loop and sparse hierarchical induction, 2026-09-09

Two previously open construction gaps are now discharged at their stated interfaces:

1. **The actual `LoopGap` file, for every natural trip count.**
   `LoopGapUniform.correct` in `Examples/CompilerExport/LoopGapQuantum.lean` proves encoded
   source/target quantum execution equality for the actual exported source and QEC ASTs,
   arbitrary input density, classical store and outcome oracle, and all syntax budgets at
   least 32 and call fuel at least 8. The construction endpoints are
   `derivation`, `replay_constructed`, `scope`,
   `actions`, `structural` and `accepted`. They decode the retained outer and complementary
   parameter-choice loops, generate the cursor history, prove every allocation/layout check,
   and connect the continuation's preparation and measurement to logical slot `2*n`.
   The count is an arbitrary `Nat`; zero and arbitrarily large counts are covered by induction.
   The older `Fin 4` tests remain useful mutation controls, but no longer bound this artifact's
   positive whole-file theorem. No source/target expansion equality, cursor path, successful
   checker result, or whole-file certificate is a theorem input.

2. **Sparse incoming reservations for the existing hierarchical lowering fragment.**
   `SparseReplay.refine_dense` constructs canonical sparse matching from exact matching while
   preserving active ports and records. Its input cursors can have unused reservation gaps.
   The proof derives a ceiling bound for each decoded body and constructs both taken and
   skipped histories, using precisely the executable producer's preparation and guard advances.
   It does not insert arbitrary administrative advances before ordinary operations.
   `HierarchicalLowering.sparse_correct` constructs the resulting histories and return
   invariants directly from accepted lowering. `sparse_compilation` additionally derives
   successful canonical replay production and exact emitted-syntax decoding. The entry
   invariant constructs its shadow cursor at the compiler's static boundary automatically;
   no shadow-cursor witnesses or intermediate histories are supplied by the caller.
   The original exact-reservation invariant and receipt signatures are unchanged.
   `SparseHierarchy.constructed` and `returned` instantiate this induction on the actual
   rotation/guard source fixture, for arbitrary exponents, unused initial prefixes and fuel.
   That regression concerns reference lowering of the source in a larger allocation context;
   it does not claim the original saved QEC file contains the shifted allocations.

**M5 remains open.** This removes the sparse-entry obstruction for the existing accepted
local/sequence/runtime-guard/embedding fragment; it does not extend `HierarchicalLowering.lower`
to parameter choices, source loops or calls. The remaining finite deliverables are:

- Construct general parameter-choice branch joins and returned symbolic bindings from lowering.
- Construct arbitrary loop-body summaries and their per-iteration context transitions, including
  nesting, descending/head-first order, record writes and allocation gaps, from accepted lowering.
- Construct gadget argument/frame substitution and returned summaries at calls, and integrate
  these constructors with the same emitted-syntax and whole-file coverage endpoint.

All three must discharge their conditions for the supported compiler forms rather than take
completed histories, summaries or decoding receipts as inputs. M1–M4 remain complete at their
recorded interfaces. M6–M8 and the OCaml/exporter/raw-text association boundary are unchanged.
The all-parameter theorem for one exported loop is not a universal proof of the OCaml emitter.

Validation: all 57 proof gates in the six new handwritten modules pass with standard Lean
axioms only. The final combined build passes 4,015 jobs, including the new whole-file loop
theorem, the sparse hierarchical regression, parameter-choice uniform correctness, common
receipt controls and the rotation/guard dependencies. The full OCaml test suite passes.
All 30 example sources compile afresh: 25 positive artifacts are identical and five negative
controls are unchanged. A fresh LoopGap export matches both the saved Lean AST and exact QEC
text by SHA256. The six new sources pass 100-column and proof-escape scans. The review script
parses and includes both new regression endpoints. Logs are
`compiler/_scratch/m5-uniform-final.log` and `m5-uniform-regression-{tests,corpus,export}.log`.

### M5 progress: construct relative callee histories, 2026-09-09

`ContextHistory` adds the compositional contract missing from absolute binding tracking.
A history contains only a fragment's new port and record writes, in newest-first order.
`Relates` proves both the generated symbolic export prefix and the exact effect of applying
those writes to the actual incoming addressing and record ledger. It preserves the incoming
data family and unaffected bindings. Its reservation count is intentionally separate: unused
capacity does not create active ports or record writers.

`LocalLowering.lower_history` and `HierarchicalLowering.lower_history` now construct these
histories together with source correspondence and outgoing invariants from successful lowering.
The induction covers every currently accepted local operation, arbitrary sequence nesting,
embeddings and nested retained runtime guards. Sequence composes newer writes before older
writes; a taken guard weakens the new export annotations without changing its writes; a skipped
guard constructs empty port histories and false record-write flags for exactly the new prefix.
The original receipt and correctness theorem signatures are preserved.

`HierarchicalLowering.returning_history` feeds the generated witnesses to
`CallReturnContext.preservation`. It constructs the callee source derivation, exact decoding
of the reference callee's emitted local syntax and the caller's returned export invariant.
No callee history, representation proof or record-certainty proof is a theorem input. Callee
entry bindings start empty and its entry invariant, local code/operand conditions and the
caller entry invariant remain explicit. Argument expressions and caller logical/record bases
are arbitrary. This is caller binding preservation, not yet full transported call execution,
caller resource-floor preservation or a universal retained-call syntax construction.

`HierarchicalLowering.sparse_history` connects the same contract to canonical sparse replay.
It constructs shadow entry cursors internally, obtains histories from accepted lowering, and
transfers them to the executable sparse producer's cursors. Both sparse return invariants and
the relative histories are conclusions; arbitrary administrative reservation steps are not used.

The new `ConstructedHistory` regression lowers the actual exported `refresh` gadget from
`CallReturn.qppm`, uniformly in its caller parameter and fuel, then derives returned tracking
for arbitrary valid caller contexts and allocation bases. Its flattened printed instructions
match the actual exported gadget. Raw AST equality does not hold because the reference retains
constant index arithmetic that production folds; printed equality is not being treated as a
semantic or parser-refinement theorem. The actual rotation/guard source additionally proves
that the two branches reserve `[2,2]` slots but expose the guarded port as `[some port, none]`.
Sparse replay and relative histories are constructed for every exponent and unused entry prefix.

**M5 remains open.** The supplied-callee-history subgap is removed for the currently accepted
fragment. The remaining constructors are still general parameter choices, arbitrary loop bodies
and retained gadget calls, including their scope/resource summaries, call-frame execution
transport and the common whole-file endpoint. This increment does not extend `lower` to those
forms, assume missing summaries, or turn printer equality into an OCaml implementation proof.
M1-M4 and M6-M8 retain their recorded boundaries.

Validation: all 27 new proof gates in five handwritten modules pass with standard Lean axioms
only. The final targeted integration build passes 4,025 jobs, including constructed histories,
actual call-return quantum controls, the uniform actual LoopGap theorem and common receipt
mutation controls. The full OCaml test suite passes. All 30 corpus sources compile afresh:
25 positive artifacts are identical and five negative controls are unchanged. The dedicated
call-return exporter reproduces its saved fixture exactly by SHA256; the rotation exporter
reproduces both its saved AST and QEC text. The review script includes the new target and parses;
the new sources pass 100-column and proof-escape scans. Logs are
`compiler/_scratch/m5-history-final.log`, `m5-history-tests.log`, `m5-history-corpus.log`,
`m5-history-call-fixture.log` and `m5-history-guard-export.log`.

### M5 progress: construct parameter-choice joins and continuations, 2026-09-09

`ChoiceContext` now builds relative histories at a parameter-choice join. Each arm receives
the original port/record bindings, while the second arm starts at the resource cursors left
by the first. The joined context reserves both arms' space. New exports from either arm are
uncertain: the unselected arm contributes no actual writes, and conditional overwrites cannot
silently expose an older binding. Existing bindings outside the overwritten range remain usable.
`ChoiceInvariant.second_entry` and `joined` derive the necessary sparse invariants, including
record ceilings and physical/syndrome/record resource floors.

`ChoiceLowering.lower` compiles the two arms and constructs this join.
`ChoiceLowering.correct` derives canonical sparse replay, output invariants and relative
histories for either predicate outcome. `lowerThen` compiles the continuation against the
generated joined context; `correct_then` constructs its replay and final history as well.
Neither branch histories, intermediate cursor lists nor a joined invariant are theorem inputs.
Positive code dimensions/rounds, accepted arm/continuation lowering, local operand/code
conditions and the incoming sparse invariant remain explicit, as in the existing local API.
Arms and continuations support the currently accepted local/sequence/runtime-guard/embedding
fragment, including symbolic rotations. This does not yet enable recursively nested parameter
choices inside `HierarchicalLowering.lower`.

The new actual OCaml fixture `ChoiceRecords.qppm` prepares joint CCZ, measures a data qubit,
conditionally overwrites different source ports and the same record in the two parameter arms,
then uses an old port/record and prepares/measures a fresh continuation port.
`ChoiceRecords.constructed` derives replay and histories from its exported source, uniformly
in every natural parameter value and source fuel. Kernel checks establish that old bindings
survive, both conditional outputs are unavailable as definite producers, the join reserves five
logical slots and the continuation ends at six logical slots, twelve physical ancillas and
eight record bits. The source width is five: one data input plus four virtual scratch positions.

`ChoiceRecordsQuantum` independently certifies the actual exported QEC at parameters 0, 1 and 2.
Its `correct` theorem covers arbitrary encoded inputs, measurement outcomes and sufficient
execution fuel/budget. Both mutations are rejected at all three values: removing `prepPlus`
and replacing T delivery with CCZ delivery. These finite actual-file checks supplement the
uniform context theorem; they do not substitute for a general emitted-syntax construction.

**M5 remains open.** The parameter-choice join/history/continuation subgap is closed for
accepted arms, but its selected semantic action tree still needs a general connection to the
two complementary retained QEC loops. Their synthetic loop binders extend the target
environment; measurement actions retain that environment, so structural action equality cannot
be assumed merely because the binder is fresh. Freshness/scoped environment transport and
predicate decoding must be proved and integrated with the recursive compiler constructor.
After that, the remaining M5 constructors are arbitrary loop-body context/resource summaries
and retained gadget calls with substitution, resource floors and returned bindings, followed by
integration into the common whole-file producer. M1-M4 and M6-M8 keep their recorded boundaries.

Validation: all 30 new proof gates in five handwritten modules are kernel checked using only
standard Lean axioms. The targeted integration build passes 4,021 jobs, including constructed
call histories and the existing uniform actual ParameterGap/LoopGap certificates. The full
OCaml test suite passes. All 30 corpus sources regenerate successfully; the 25 positive
artifacts are identical and the five negative controls are preserved. A fresh export matches
both saved ChoiceRecords AST and QEC files by SHA256. The regression is included in `dune
runtest`, the aggregate Lean imports and `ReviewQecExamples.ps1`; the review script parses.
Logs: `compiler/_scratch/m5-choice-final.log`, `m5-choice-tests.log`, `m5-choice-corpus.log`
and `m5-choice-fresh-export.log`. No full-repository build or OCaml executable refinement is
claimed by this targeted validation.

### M5 progress: retained choice decoding and source-directed composition, 2026-09-09

The selected-tree limitation of the preceding choice increment is removed for accepted arms.
`ChoiceSyntax.loop_decoding`, `decoding` and `then_decoding` construct exact decoding of the
generated two-loop choice and its continuation. The loop bodies are still retained in syntax.
Their measurement actions contain the actual environment extended by the loop binder;
no equality with an action carrying the original environment is assumed.

`EnvironmentTransport.Equivalent` captures equal scalar/table evaluation and resource inventories.
Its checked transport lemmas preserve prepared-port representations, record histories, local
conditions, full/sparse context invariants and relative branch histories. Binding zero to a
name whose previous lookup defaults to zero constructs this equivalence. The source context is
kept fixed. `ChoiceSyntax.correct` applies the arm proof in that actual target environment,
then transports the result back to the outer environment. `correct_then` compiles and proves
the continuation there, with no intermediate context or decoding derivation supplied.

The predicate review found different equivalent representations in the existing Lean and OCaml
translators. `PredicateLowering` proves the existing `ofGExpr`/`ofGPred` evaluator semantics
for arbitrary scalar and table environments, including bit tests. `ProductionPredicate` models
the actual `gexpr.ml` forms: equality is a product of complementary strict comparisons, and
testBit is the remainder of division by a power of two. Its correctness theorem includes
the existing proved constant folder. The choice syntax uses this latter translator. This is
not a proof about executing OCaml machine-integer arithmetic, parser implementation or raw bytes.

`ChoiceSpine.lower` provides a source-directed entry point for choices and surrounding sequences.
It lowers predicates, threads compiler contexts, assigns successive `rv_g`/`rv_e` names and
constructs the output tree. `derive`, `Output.decoding` and `correct` derive exact emitted
decoding, canonical sparse replay, output invariants and relative histories from acceptance.
Arms still use the existing hierarchical compiler. Caller inputs are the initial sparse
invariant, positive code dimensions/rounds, local code/operand conditions, and the explicit
requirement that generated scalar names have default-zero lookups. The concrete fixture proves
this naming requirement for every serial; it is not assumed. There is no supplied predicate
translation, intermediate history, joined context or target decoding premise in this entry point.

`ChoiceRecordsSyntax` constructs the retained syntax and replay for the actual guarded-overwrite
source for every natural parameter and source fuel. Its loop-bound ASTs match the actual OCaml
export exactly. Both the actual artifact and the constructed file pass the common quantum
producer at parameters 0, 1 and 2. The new `ChoiceSpine` regression sends the entire actual
source through one compiler call and derives its decoding, sparse replay and final histories
uniformly in parameter/fuel. Finite common-producer checks also accept that returned file.
The all-parameter theorems cover constructed syntax; the finite actual-file checks are not
being promoted to a universal OCaml implementation-refinement theorem.

**M5 remains open.** Remaining work within its existing scope is recursive choice integration
inside arms/guards/embeddings, arbitrary loop-body context and resource-summary construction,
retained gadget-call substitution/resource/return integration, and the common whole-file
endpoint for those constructors. `ChoiceSpine` currently refuses unsupported arms; it does not
establish completeness for them. Existing `HierarchicalLowering` APIs and M1-M4/M6-M8 boundaries
are unchanged. The next step is recursive arm integration using these same environment and
join lemmas, rather than another assumed emitted-tree correspondence.

Validation: all 43 new proof gates in seven handwritten modules pass with standard Lean axioms
only. The final targeted build passes 4,033 jobs, including the existing uniform ParameterGap,
LoopGap and constructed-call-history regressions. The full OCaml tests pass. All 30 corpus
sources regenerate successfully, with 25 positive artifacts identical and five negative controls
preserved. Fresh ChoiceRecords AST/QEC exports match their saved files by SHA256. The review
script parses and includes the source-directed regression; all new modules meet 100 columns and
pass proof-escape scans. Logs: `compiler/_scratch/m5-retained-final.log`, `m5-retained-tests.log`,
`m5-retained-corpus.log` and `m5-retained-fresh.log`. This remains targeted integration validation,
not a claim that the repository's unrelated aggregate-build blockers have been resolved.

### M5 progress: recursive arms, embeddings and generated headers, 2026-09-09

`RecursiveChoice.lower` now accepts nested parameter choices inside either arm and through
embeddings. It gives both arms the incoming bindings, advances resource bands through both
compiled arms, and assigns distinct successive choice names. The source-directed induction
constructs sparse replay, output invariants and relative histories; these are not caller inputs.
`Output.decoding` constructs exact decoding of the retained target loops, including their real
binder environments. Embedding entry and return preserve the caller's placement and bindings.
The existing `ChoiceSpine` and `HierarchicalLowering` interfaces remain intact.

`RecursiveChoiceFile` collects all compiled arms into a declaration/resource summary and
generates a standalone file. Its header theorem establishes header validation from the input
header and declared width. `correct_generated` derives merged-declaration membership from
operand conditions and uses the recursive correctness theorem. This does not yet establish
the general whole-file scope/resource checker: its header theorem is explicitly only a header
theorem. Positivity, operand conditions, an initial sparse invariant and fresh administrative
names remain the stated inputs to the semantic construction.

Two actual OCaml exports exercise this extension. `NestedChoice` has three parameter paths,
guarded magic preparations and record overwrites, an old CCZ binding used after the join, and
a fresh preparation in the continuation. `NestedEmbedding` shifts that program to data wire
one and then measures caller wire zero. Both have context/replay/decoding proofs for every
natural parameter and source fuel. Their generated files use generated headers and declarations,
not copied target metadata. Nested loop-name/bound ASTs match the actual exports exactly.
The actual and generated files also pass the common quantum certifier at parameters 0, 1 and 2.
`NestedChoice.actual_correct` states actual source/target quantum execution equality for every
logical input, initial records, outcome assignment and sufficient execution fuel at those
parameters. Removing plus preparation or replacing T delivery with CCZ is rejected. These
finite checks are not a universal OCaml implementation-refinement theorem.

**M5 remains open.** The remaining obligations within the existing milestone are:

1. Choices nested under runtime guards: derive the skipped branch's allocation ceiling and
   weakened exports from recursive lowering, keeping reservations separate from active writes.
2. Arbitrary loop bodies: construct per-iteration contexts, resource pitches and returned
   bindings, and prove the retained syntax against those generated summaries.
3. Retained gadget calls: integrate substitutions, resource floors and returned bindings with
   the same source-directed compiler and its constructed callee histories.
4. Common whole-file scope/coverage integration for those constructors and recursive choices.

The next proof is the recursive guard's skipped-allocation bound and closure, using the
existing sparse replay convention. M1-M4 and M6-M8 retain their recorded boundaries.

Validation: all 34 new proof gates in five handwritten modules pass using standard Lean axioms
only. The final targeted integration build passes 4,016 jobs, including ParameterGap, LoopGap
and ConstructedCallHistory. Full OCaml tests pass. Corpus regeneration compiles all 30 sources,
preserves all 25 positive artifacts and the five negative controls, and writes no changes.
Fresh exports of both new fixtures match the saved AST and QEC files by SHA256. The regressions
are included in the OCaml tests, aggregate imports and review script; the script parses and the
new modules pass width/proof-escape scans. Logs: `compiler/_scratch/m5-recursive-verified.log`,
`m5-recursive-tests.log`, `m5-recursive-corpus.log` and `m5-recursive-fresh.log`. This is targeted
integration validation, not a full-repository build or an OCaml implementation-refinement proof.

### M5 progress: recursive runtime guards and constructed whole-file checks, 2026-09-09

`RecursiveChoice.lower` now accepts recursively nested choices, guards and embeddings.
`SparseReplayBounds.Derivation.ceiling_bound` derives the selected target's allocation ceiling
from replay and the resulting cursor bounds. The recursive guard proof uses it to advance the
skipped branch's reservation without inventing active ports or records. `Lowered.growth`
and the existing relative histories derive both taken and skipped return contexts. Exact
retained-syntax decoding is constructed for this additional constructor.

`RecursiveChoiceBounds` derives the four resource windows from accepted lowering, allowing
unused bands in parameter arms. `RecursiveChoiceData` supplies the stronger source bounds
needed for recursive choices: the previous local operand collector intentionally did not
traverse choice arms. A checked negative regression shows that an out-of-range operand in
an unselected arm cannot satisfy the new bound. The previous local theorem was restricted
to its accepted fragment; this finding is a missing extension obligation, not a demonstrated
unsoundness of that theorem.

`RecursiveChoiceScope.file_correct` now constructs a `FileReceipt` containing replay, output
invariants, relative histories and the actual whole-file scope check. Header and target
expansion follow from the generated file. `RecursiveChoiceCoverage` derives acceptance by
both `FileStructure.certify` and the common `FileQuantum.certify` producer under the existing
explicit code validity, sign/rank, virtual layout, source-capacity and local-action contracts.
Whole-file scope, target decoding, intermediate histories and an initial logical-layout
certificate are no longer caller inputs for this fragment.

The new actual OCaml `GuardNestedChoice` export nests runtime guard / parameter choice /
runtime guard and checks a following caller continuation. Its context/replay/decoding and
whole-file-scope constructions hold for every natural parameter and source fuel. The actual
and generated files pass the common quantum certifier at parameters 0, 1 and 2. Missing plus
preparation and changed T-to-CCZ delivery are rejected at each parameter. Retained loop bounds
match the actual export. `GuardNestedChoice.actual_correct` establishes encoded source/target
quantum execution correspondence for every logical input, initial record map and outcome
assignment at those parameters, with arbitrary sufficient target budget and execution fuel.
These checks do not establish universal OCaml implementation refinement.

**M5 remains open with two constructor integrations and their common endpoint remaining:**

1. Arbitrary loops: derive per-iteration contexts, resource pitches and indexed returned
   bindings from accepted lowering, then prove the retained loop syntax against that summary.
2. Retained gadget calls: integrate substitution, resource floors and returned bindings with
   the source-directed lowering and its constructed callee histories.
3. Extend the now-constructed common whole-file endpoint to those two constructors.

Recursive choices under guards and whole-file scope/coverage for the currently accepted
recursive fragment are closed. M1-M4 and the separate M6-M8 implementation/parser/raw-text
refinement boundaries are unchanged. The next construction is the general loop summary and
its symbolic returned bindings; the existing uniform LoopGap artifact proof alone is not
that construction.

Validation: all 39 new proof gates in eight handwritten modules pass with standard Lean axioms
only. The final targeted integration build passes 4,037 jobs, including NestedEmbedding,
LoopGap and ConstructedCallHistory. Full OCaml tests pass. Corpus regeneration compiles all
30 sources, preserves all 25 positive artifacts and five negative controls, and writes no
changes. The fresh GuardNestedChoice AST and QEC exports match the saved files by SHA256.
The new regression is registered in OCaml tests, aggregate imports and the review script.
The script parses; the new modules pass width, null-byte and proof-escape scans. An interrupted
file edit was restored from the checked contents and all final affected Lean targets rechecked.
Logs: `compiler/_scratch/m5-guard-final.log`, `m5-guard-tests.log`, `m5-guard-corpus.log` and
`m5-guard-fresh.log`. This is targeted integration validation, not a full-repository build.

### M5 progress: symbolic loop records and checked binder selection, 2026-09-09

A real producer/consumer example exposed an OCaml completeness bug: a producer writes
`c[2*i+1]` for `1 <= i < n+1`, and a consumer reads `c[2*j+1]` over the same range. R1 refused
it because natural-index division did not simplify its inverse candidate to `j`. `match_export`
now also tries in-scope binders when the arithmetic candidate fails. Every candidate must pass
the same normalized re-substitution equality and range-containment checks. Existing successful
inverse selections retain their priority. The fixture now emits `c[(j-1)*2,(j-1)*2+2)`.
OCaml controls reject a different read expression and a reader range extending beyond the
producer. The broader tests still reject ambiguous loop overwrite order.

`SymbolicLoopAffine.step_sound` proves the symbolic export admission test for every scalar
and table environment. Sampling zero and one proposes a stride; a normalized whole-expression
identity is required before acceptance. It derives positive stride, injectivity and the exact
affine entry for arbitrary nonzero lower bounds. `candidate_sound` and `candidate_unique` prove
why re-substitution selects the actual producing iteration. A square-index regression has the
same zero/one samples as a linear index but is refused by the whole-expression check.

`SymbolicLoopRecords` generates affine entries and translated measurement pairs from symbolic
body exports. Its history theorem identifies these entries with the actual source-index
expressions at each iteration. `lookup` connects the generated summary to iteration-ordered
writes and an arbitrary caller record store, including arbitrary guarded outcomes. Empty loops
return no writes without requiring affine body indices. The earlier affine-return theorem's
source-coefficient correspondence is now derived rather than supplied.

`AffineLoopRecords` extracts producer and consumer indices from the actual exported source AST.
Its record lookup and emitted-selector-band theorems hold for every trip count and in-range
iteration. The actual QEC file passes the common quantum certifier at counts 0, 1, 2 and 3;
`actual_correct` proves source/target quantum execution correspondence for every logical input,
record map, outcome assignment and sufficient fuel at those counts. Moving the selector to the
next iteration is rejected for nonempty tested loops. The regression also covers an empty loop
with a non-affine body summary.

**M5 remains open.** This closes the symbolic-expression-to-affine-record-summary connection,
not the full recursive loop constructor. `SymbolicLoopRecords.lookup` starts with body export
sites and their outcome flags; it does not derive those sites from accepted recursive body
lowering. The next integration must put loop summaries into the compiler context and connect
body histories, resource pitches and exact retained loop syntax. The current scalar-record
history representation has one outcome flag per scalar export and cannot simply stand for a
whole indexed loop family. Reusing the new summary theorem in that context migration is the
next task; another standalone affine arithmetic theorem is not a substitute. Retained gadget
call construction and the common whole-file endpoint for loops/calls also remain open. M1-M4
and M6-M8 retain their recorded boundaries; this is not universal OCaml/parser refinement.

Validation: all 24 new proof gates in three handwritten modules pass with standard Lean axioms
only. The final targeted integration build passes 4,045 jobs, including GuardNestedChoiceFile,
LoopGap and ConstructedCallHistory. Full OCaml tests pass. All 30 corpus sources compile;
25 positive artifacts remain identical and five negative controls remain preserved. No corpus
files were rewritten. The new regression is included in Dune, aggregate imports and the review
script; the script parses and the new modules meet the 100-column limit. Logs:
`compiler/_scratch/m5-affine-final.log`, `m5-affine-all-tests.log`, `m5-affine-corpus.log` and
`m5-affine-fresh.log`. This is a targeted build, not full-repository validation.

### M5 progress: mixed record context and constructed body envelopes, 2026-09-09

`RecordFamilies` stores scalar writes and symbolic loop-family descriptors in one newest-first
list. A family retains its binder, bounds, record pitch, outer base and body exports. The lookup
proof connects accepted selection to actual iteration-ordered writes and arbitrary caller
records. Uncertain hits and unsupported nonempty families stop lookup; they cannot reveal an
older scalar value. Empty families preserve the caller. This resolver is evaluated in a
parameter environment; it is not yet the production compiler's symbolic selector generator.

`FamilyCompilerContext` embeds the old scalar invariant without changing that API. Its joint
invariant retains factor scope, active port tracking and the separate reserved allocation
ceiling. Preparations, scalar writes and completed families preserve this invariant.
Conditional-frame replay follows from mixed-record selection and accepted factor lowering.
The family-write operation accounts for records only: it is not a claim that executing a loop
leaves physical reservations or prepared ports unchanged.

`LoopBodyLowering.lower` compiles a body using the checked recursive compiler and constructs
four certified resource envelopes: physical ancillas, record bits, syndrome bits and logical
ancillas. Each envelope is binder independent and bounds the compiled body at every in-range
iteration, including table-indexed demands supported by the existing bound walk. Body exports
are extracted from the before/after compiler contexts. `Result.correct` constructs body replay,
exit invariants, relative histories, the exact export-prefix equation and outcome flags for
certain writes. Body export sites and branch histories are no longer extra inputs at this
boundary. Existing operand, code, input-invariant and freshness contracts remain explicit.
The entry coordinate system is still chosen by the caller; outer-loop relocation is not proved
by this body theorem.

The actual `MixedLoopRecords.qppm` fixture writes scalar `m[0]` and `c[3]`, produces `c[2*i+1]`
in a loop starting at one, consumes that family in another loop, reads the earlier `m[0]`,
then overwrites and reads scalar `c[3]`. Its producer body is extracted from the OCaml-exported
source AST. The checked body compiler produces the family and pitches 3/2/0/0. Context
preservation, old-record preservation, newest scalar selection and actual emitted selector
bands are proved uniformly in the parameters. Finite checks cover empty/nonempty mixed lookup,
an uncertain family hiding an old scalar, the actual whole-file quantum certificate at counts
0 through 3, and a corrupted final selector that incorrectly reads the earlier scalar band.
Whole-file execution correctness quantifies over arbitrary logical inputs and outcomes and
all sufficient fuel at those tested counts; it is not a universal parametric whole-file proof.

**M5 remains open.** The new family context and body constructor are checked interfaces, not
yet constructors of the existing recursive lowering induction. Remaining work is:

1. Adopt family-aware records throughout that walk and compose accepted body histories after
   relocating each iteration into its computed slots. Include returned prepared ports and the
   final reservation ceiling, including empty loops and skipped writes.
2. Construct exact retained-loop syntax decoding from that induction. The current evaluated
   lookup proof does not by itself construct the symbolic selector emitted by OCaml.
3. Integrate retained calls with substitutions, floors, returned bindings and callee histories;
   then extend the common whole-file endpoint to both loops and calls.

M1-M4 and the separate M6-M8 implementation/parser/raw-text boundaries are unchanged. No
universal OCaml correctness or M5 closure is claimed.
Validation: all 31 new proof gates in four handwritten modules pass with standard Lean axioms
only. The final targeted integration build passes 4,053 jobs, including GuardNestedChoiceFile,
LoopGap and ConstructedCallHistory. Full OCaml tests pass with the new export rule. Corpus
regeneration compiles all 30 sources, preserves all 25 positive artifacts and five negative
controls, and writes no changes. Fresh MixedLoopRecords AST/QEC exports match the saved files
by SHA256. The regression is registered in Dune, aggregate imports and the review script.
The script parses, the new modules meet the 100-column limit and pass proof-escape/null-byte
scans, and the affected tracked files pass whitespace checks. Logs:
`compiler/_scratch/m5-family-final.log`, `m5-family-tests-final.log`, `m5-family-corpus.log`
and `m5-family-fresh.log`. This is targeted integration validation, not a full-repository build.
### M5 progress: relocated record histories and final record ceiling, 2026-09-09

`LoopRecordHistory` closes the record-history relocation sub-obligation. `row_eq` identifies
one iteration's actual body history with its family cells after translating record bands.
`actual_eq` and `execute_eq` identify the full family with sequential iteration updates.
The proof retains newest-first site order, repeated source keys, skipped writes, the empty
loop and arbitrary caller records. Only newly written pairs move; old caller pairs do not.
`exported_row` and `exported_shape` construct corresponding symbolic returned-record entries
using simultaneous binder substitution and the computed slot offset. Bounds are evaluated
before installing the loop binder.

`compiled_tracked` uses the body replay's `ContextHistory.Relates` receipts to derive family
shape and known outcome flags, then establishes caller tracking after sequential updates.
`row_bounded` derives the translated row bound from the body exit's record ceiling and the
certified pitch. `compiled_bounded` carries that bound through all iterations and derives the
final ceiling `base + count * pitch`, given the initial caller ceiling. These are record
composition results; they do not assert that a source loop has already generated the supplied
per-iteration cursors, receipts or preparation effects.

The actual MixedLoopRecords regression now extracts the measurement operation from the
accepted body output, checks that it is the complete one-item body and constructs its history
using `ContextHistory.step`. No measurement outcome flags or export-history equations are
supplied by the example. `compiled_records` and `caller_record_preserved` cover every natural
trip count and arbitrary caller record stores. `body_row` identifies the exact translated
write from that constructed history, and `loop_record_ceiling` proves the final record bound.
`relocated_emission` compares generated returned-record syntax with the actual OCaml-emitted
producer band for arbitrary in-range iterations. The earlier actual-file quantum acceptance
and stale-selector refusal checks remain registered and checked at counts 0 through 3.

**M5 is not closed.** The remaining outer-loop constructor must derive its actual cursor
sequence and body-entry invariants, including caller imports, binder hygiene, returned prepared
ports and physical/logical reservation capacity. The record component of that composition is
now proved. It must still connect the joint induction to the exact retained loop program and
symbolic selector generation. Retained calls and the common whole-file endpoint for loops and
calls remain open. M1-M4 and the separate M6-M8 boundaries are unchanged. The new record theorem
must not be substituted for a universal source/target execution or OCaml-refinement theorem.
Validation: all 26 new proof gates (17 general lemmas and nine actual-example lemmas) pass
with standard Lean axioms only. The final targeted integration build passes 4,054 jobs,
including GuardNestedChoiceFile, LoopGap and ConstructedCallHistory. Full OCaml tests pass.
All 30 corpus sources compile; all 25 positive artifacts remain identical, all five negative
controls remain preserved, and no files are regenerated in place. Fresh MixedLoopRecords
source/target exports match the saved artifacts by SHA256. The existing aggregate import and
review-script target include the extended regression. Width, null-byte, proof-escape and
review-script parsing checks pass. Logs: `compiler/_scratch/m5-history-final.log`,
`m5-history-tests.log`, `m5-history-corpus.log` and `m5-history-fresh.log`. This is a targeted
integration build, not a full-repository build.
### M5 progress: constructed joint re-entry and sparse source effects, 2026-09-09

This review found and proved a concrete obstruction in the old binding invariant. After writing
m[0] to (0,2), writing c[3] to (2,4) prepends the latter pair to the allocation log. Re-tracking
only the preserved m binding with equality of entire record stores is then impossible: its
reconstructed log necessarily starts with (0,2), whereas the real log starts with (2,4).
`LoopRecordReentry.exact_log_obstruction` proves this counterexample in Lean.

`RecordComposition.Tracks` and `RecordFamilies.Tracks` now compare record lookup functions.
This deliberately generalizes their binding predicates; it does not redefine allocation safety.
The real cursor's complete `records.used` log, `LocalLowering.Invariant.recordCeiling` and
`ContextHistory.Relates.ledger` remain unchanged. Existing selector, write, preparation, guard,
family-return and choice-join proofs are re-established against the generalized predicates.
No theorem statement was replaced with an assumed compiler-success or semantic-equality premise.

The resulting integration closes these specific missing inputs:

- `EffectLoopEntry.reenter_records` reconstructs full tracking from preservation of unwritten
  namespaces. Written namespaces become uncertain barriers, while unrelated records remain
  usable despite subsequent allocations. This is stronger than the earlier selector-only result.
- `SparseSourceEffects.inferred` derives the same computed source effects directly from the
  current compiler's sparse replay. Reservation gaps preserve bindings. Structural expansion is
  covered for every loop count and call depth, using the checked, inferred gadget effect table.
  A separate dense `SourceComposition.Derivation` is no longer needed for this inference.
- `LoopReentryContext.restore` combines imported active ports and record bindings with the
  actual exit cursor and all four ordered resource boundaries. Both initial masking and every
  exit branch obtain full sparse invariants; no allocation log is reset or discarded.
  `entry_idempotent` proves that repeated masking produces the same imported bindings, so
  later iterations do not accumulate additional weakening.
- `LoopBodyReentry.correct` combines accepted body lowering, inferred effects, reconstructed
  exact histories, exit invariants and the joint re-entry invariant. Body preservation, output
  histories and re-entry tracking are conclusions, not caller-supplied proof obligations.

The actual MixedLoopRecords regression checks the allocation-log counterexample, preservation
of m after c is written, refusal of a potentially overwritten namespace, and the unchanged full
allocation log and ceiling. Its exported producer body instantiates the combined theorem for
arbitrary parameters, iteration indices and call fuel, with entry, operand and freshness
conditions discharged in the example. Existing whole-file quantum checks at counts 0 through 3
and the stale-selector negative controls remain separate registered checks.

**M5 is still open.** This is body-boundary reconstruction at a fixed environment, not yet the
outer-loop execution induction. The remaining integration is finite and unchanged in scope:

1. Transport imported bindings through the loop binder and relocate each accepted body into its
   computed physical, syndrome, record and logical slots. Derive the actual iteration cursor
   sequence and returned prepared ports, including empty loops and skipped preparation branches.
2. Connect that joint induction and the family context to the exact retained-loop syntax and
   symbolic selectors emitted by the compiler.
3. Integrate retained calls, substitutions, floors and returned bindings, then extend the common
   whole-file endpoint to loops and calls.

M1-M4 retain their stated contracts. M6-M8 remain the separate implementation, parser and raw-text
refinement boundaries. Neither the new body theorem nor the finite example checks close them.
Validation: all 42 new proof gates pass with standard Lean axioms only. The final targeted
integration build passes 4,077 jobs, including the directly affected record-context APIs,
GuardNestedChoiceFile, LoopGap, EffectContexts, ConstructedHistory and ConstructedCallHistory.
Full OCaml tests pass. Corpus regeneration compiles all 30 sources, preserves all 25 positive
artifacts and five negative controls, and writes no changes. Fresh MixedLoopRecords Lean/QEC
exports match their saved artifacts by SHA256. The new example is registered in the aggregate
imports and review script. Width, proof-escape, null-byte, whitespace and script-parsing checks
pass. Logs: `compiler/_scratch/m5-reentry-final.log`, `m5-reentry-tests.log`,
`m5-reentry-corpus.log` and `m5-reentry-fresh.log`. This is targeted compiler/example integration
validation, not a full-repository build. No source files were staged, committed or pushed.

### M5 progress: constructed iteration paths and returned record families, 2026-09-09

The fixed-environment body theorem is now connected to an arbitrary finite iteration induction:

- `LoopBinderContext.free` checks that retained port and record expressions do not capture the
  loop binder. `transfer` transports full sparse invariants as that binder advances; `leave`
  restores the enclosing scalar scope. The real active-port map and complete allocation ledger
  are preserved. Only the ordered allocation positions are a separate arithmetic premise.
- `CompiledLoopIterations.histories` starts from accepted symbolic body lowering and constructs
  every intermediate cursor list, body replay, next-entry invariant and exact branch history.
  There are no supplied iteration cursors, replay receipts or intermediate invariants.
- `CompiledLoopSyntax.correct` composes that induction with the retained source loop, reading its
  bounds before installing the binder. `decoding` constructs the retained target-loop derivation
  directly from the compiled output. Trip counts are arbitrary, including zero.
- `CompiledLoopRecords.path` recovers a predecessor path for every final branch. `ledger` proves
  that its sequential writes reproduce the entire actual record store, including the used log.
  `correct` combines accepted lowering, constructed replay and returned-family tracking. The
  family descriptor contains already-positioned symbolic bands; its zero additional translation
  does not discard or reduce reserved capacity. No history, family-shape, outcome-flag or ledger
  equality is a theorem input.

The remaining M5 integration is explicitly unchanged in scope:

1. Adopt loop and retained-call constructors in the common recursive lowering walk, including
   nested combinations and the family context used by later source reads.
2. Derive symbolic slot relocation and the arithmetic room premises from computed envelopes;
   construct returned prepared-port summaries and their joins, alongside the now-constructed
   record families. Imported-binder hygiene remains an explicit admissibility condition.
3. Connect that common walk, returned bindings and generated syntax to the uniform whole-file
   scope, capacity, allocation and quantum endpoint.

M5 remains open until these three integrations pass. M1-M4 retain their stated contracts;
M6-M8 retain the separate production, parser, raw-text and OCaml-refinement boundaries. The
retained-syntax theorem above describes reference lowering. Comparing an exported body's
printed surface does not by itself prove the raw-text or OCaml-refinement connection.

The actual `MixedLoopRecords` producer instantiates the induction at physical base 6 with
pitch 3 and record base 4 with pitch 2, for every parameter and source fuel. Its imported m
binding survives; the c overwrite barrier is retained; the returned family is derived from
the real prefix and constructed iterations. A checked counterexample rejects a record index
captured by the loop binder. The emitted body surface matches the actual export. The actual
`LoopGap` source body separately instantiates the same induction for both T/Y preparation
arms and arbitrary counts, with two reserved logical slots per trip. Neither new example
supplies intermediate histories or iteration invariants. Both are registered in the aggregate
imports and the example-review script.

Validation: all 42 new proof gates pass with standard Lean axioms only. The final targeted
integration build passes 4,083 jobs, including GuardNestedChoiceFile, LoopGap, EffectContexts,
ConstructedHistory, the existing Compile.ConstructedCallHistory module and CallReturnCorrect.
Full OCaml tests pass. Corpus regeneration compiles all 30 sources, preserves all 25 positive
artifacts and five negative controls, and writes no changes. Fresh MixedLoopRecords and LoopGap
Lean/QEC exports match their saved artifacts by SHA256. Width, whitespace, null-byte,
proof-escape and review-script parsing checks pass. Logs: `compiler/_scratch/m5-iterations-final-checked.log`,
`m5-iterations-tests.log`, `m5-iterations-corpus.log`, `m5-iterations-fresh.log` and
`m5-iterations-gap-fresh.log`. This is targeted compiler/example integration validation,
not a full-repository build. No files were staged, committed or pushed.

### M5 progress: constructed enclosing positions and loop port lookup laws, 2026-09-10

`LoopPortReturn` follows the uncertainty-barrier convention of `rules1.ml:lift_loop_anc`.
New preparations inside a loop do not become definite caller bindings. Folded constant source
slots produce precise barriers; symbolic slots produce a broad barrier. The proof transports
actual branch writes to the enclosing environment, constructs tracking across all iterations,
and proves that one symbolic barrier summary permits only sound final caller lookups. It
handles skipped preparation writes and the compiler's statically empty-loop exception.

`LoopExitPosition.close` constructs all four returned allocation expressions by simultaneous
substitution of the terminal binder value `lower + (upper - lower)`. The enclosing sparse
invariant follows from the constructed final iteration invariant. No arbitrary returned
allocation state or allocation-position equality is supplied by a caller.

`CompiledLoopExit.correct` combines accepted body lowering, constructed iteration replay,
the generated enclosing allocation state, exact returned record-family tracking and the
single-summary port lookup law. The actual `LoopGap` source body instantiates the enclosing
state theorem for every parameter and source fuel. Controls check its two returned port
barriers, unrelated and overwritten imports, a later definite replacement, static emptiness,
folded constant offsets, symbolic slots and skipped preparation writes.

This is a further M5 component, not M5 closure. In particular:

1. The enclosing sparse invariant uses the stable, effect-pruned entry bindings. The separate
   lookup theorem covers the production single-barrier summary; it does not yet construct a
   joint `SymbolicPorts.Tracks` witness for that collapsed summary in the returned context.
2. The body is already positioned. Conditions, fresh administrative names, imported-binder
   hygiene and per-iteration allocation room remain explicit premises. Automatic symbolic
   relocation and room derivation from computed envelopes still need integration.
3. The common recursive walk must adopt loops and retained calls, their returned family/port
   contexts and generated syntax, then extend the uniform whole-file endpoint. M1-M4 keep
   their stated contracts; the separate M6-M8 implementation/parser/raw-text boundaries remain.

The corpus review found that the `parallel_frames` contract fixture generator omitted the
resource-summary footer. Its instructions and declarations already matched. The generator now
writes the same footer as the exporter, and the saved QEC artifact has been refreshed.

All 23 new proof gates pass with standard Lean axioms only. The combined theorem passes in
`compiler/_scratch/m5-compiled-exit.log`. The targeted example and record-loop integration build
passes 4,042 jobs in `m5-loop-exit-final.log`; this is not a full-repository build. The new example
is registered in the aggregate imports and review script. Width, whitespace, null-byte,
proof-escape and review-script parsing checks pass. Full OCaml tests pass in
`m5-ports-tests-final.log`. Corpus checking in `m5-ports-corpus-final.log` preserves all 26
positive artifacts and five negative controls (31 sources). Fresh LoopGap Lean/QEC exports
match their saved artifacts by SHA256; the repaired contract fixture also matches its fresh
export. No files have been staged, committed or pushed during this work.

### M5 progress: joint loop return context and scoped parent-count repair, 2026-09-10

The returned-context gap in the previous checkpoint is now closed:

- `PortBarrierCollapse.collapse` replaces any finite prefix of barrier histories with one
  barrier summary while preserving the complete active-port map and older exports. Every
  marker retains matching writes in their actual newest-first order. Overlapping markers
  agree on the newest value; this is not an assumption that writes can be reordered freely.
- `LoopPortContext.summary_tracks` constructs `SymbolicPorts.Tracks` for the production single
  summary from the constructed iteration paths, including static emptiness and skipped writes.
- `FamilySparseContext` combines the actual branch's port map, parametric record families,
  reservation bound, all four resource floors and naming conditions. Its factor and selector
  theorems apply to the actual cursor, independently of unused reserved logical slots.
- `CompiledLoopContext.correct` constructs this joint context from accepted positioned body
  lowering. It supplies both returned histories automatically. `ConstructedLoopContext` uses
  actual LoopGap and MixedLoopRecords source bodies for every parameter and source fuel, and
  checks a later caller record read, newest-record selection and overlapping port barriers.

The allocation review found and repaired a concrete production bug. A one-trip loop can read
an imported logical block and a freshly prepared block, both temporarily numbered zero in
separate allocation scopes. R1 counted one parent before relocation, then emitted two distinct
parents. The actual Steane example allocated 18 syndrome bits and 25 physical ancilla slots;
its two parents require 36 syndrome bits and 43 physical ancilla slots. R1 now distinguishes
logical allocation scopes when counting temporary parents. The final addressed-block counter
used by R2 retains its original alias semantics, including aliases with differing metadata.

`ScopedParentCount` proves the scoped count equals the cardinality of distinct origin/index
keys, bounds it by the number of factors, and checks the temporary-index counterexample and
fresh-band relocation case. `ScopedLoopParents` recognizes the actual repaired exported
protocol, checks its Steane declaration and both parent footprints, and rejects the former
undersized extraction/decoder bands. The helper's explicit plus preparation is checked too.
The OCaml regression covers all three loop forms, same-scope aliases, symbolic aliases and
unchanged R2 alias interpretation. Its fixture is registered for regeneration and Lean review.

M5 remains open for these two integrations; no supported-form boundary has been narrowed:

1. Derive positioned body lowering and allocation room from the computed envelopes, including
   logical allocation origins and exact parent footprints. The new scoped counter alone is
   not a uniform relocation theorem. Production's statically single-trip entry also retains
   imports that the current general reference iteration entry conservatively masks.
2. Adopt loops and retained calls in the common recursive walk, including nested combinations,
   returned family/port contexts and symbolic selector generation; carry that walk to the
   uniform whole-file scope, capacity, allocation and quantum endpoint.

M1-M4 retain their stated contracts. M6-M8 remain the separate production/parser/raw-text
refinement boundaries. The checked example protocol is not a claim of full raw-file quantum
correctness, and none of these checks close M5 by restricting it to finite examples.

Validation: all 44 new proof gates pass with standard Lean axioms only. The targeted Lean
integration passes 4,053 jobs in `compiler/_scratch/m5-context-final.log`, including the existing
shared-parent controls; this is not a full-repository build. Full OCaml tests pass in
`m5-context-tests-final.log`. New-file width, whitespace, proof-escape and null-byte checks,
Git whitespace checks and review-script parsing pass.
The corpus check in `m5-context-corpus.log` preserves all 26 positive artifacts and five
negative controls (31 sources). Fresh ScopedLoopParents Lean/QEC exports match the saved
artifacts by SHA256. No files have been staged, committed or pushed during this work.

### M5 progress: nested parent relocation and computed iteration room, 2026-09-10

`LogicalRelocation.factor` models the depth-sensitive factor action of production `shift_lanc`.
It preserves the family, logical index, Pauli axis and binding depth. Its two proof boundaries
are deliberately different:

- `scoped_count` and `stages_count` preserve the scope-aware parent count under any finite
  sequence of intermediate shifts, without an allocation-freshness premise. Enclosing scopes
  may still use overlapping temporary indices at an inner-loop boundary. Erasing origins
  there is unsound: the new three-depth control has three scoped parents but only two
  temporarily addressed parents after its first shift.
- `keys`, `exact_parents` and `staged_parents` identify the final addressed parents when each
  coordinate region is internally coherent and the new region starts after every imported
  address. `regions_of_bands` derives coherence from disjoint per-depth allocation intervals.
  These premises are allocation facts, not an assumed parent-count equality. `slot_parents`
  covers arbitrary symbolic loop slots; `exact_width` and `checked` apply the derived demand
  to the explicit merge/extract/decode/split protocol for arbitrary code parameters.

`LoopBodySlots.room` derives all four iteration-room inequalities directly from the accepted
`LoopBodyLowering.Result` and its computed bound certificates. It uses binder-free caller
bases and lower bound, not a supplied numerical room inequality. These functions position
resource counters only; they do not claim to relocate port/record exports or instructions.
`ConstructedRecordLoop.computed_start` and `computed_finish` connect those generated positions
with the actual MixedLoopRecords reference lowering. Its replay, returned record-family and
joint returned-context examples now use `computed_room` for every in-range trip, including
an empty loop and the nonzero source lower bound.

`RelocatedParents` connects the saved ScopedLoopParents export with the relocation function
and proves both extraction footprints for every index valuation. It also checks duplicate
operands, data-block sharing across logical indices, nested symbolic offsets, and rejects
missing reservation/region-separation claims. The production OCaml regression exercises the
actual `shift_lanc` transform in 2,340 list/valuation cases, all three loop forms and a nested
three-parent source program. A two-stage control separately checks intermediate scoped counts
and final addressed counts. No production compiler behavior was changed in this checkpoint.

M5 is still open. The remaining integration is substantive and has not been replaced by
finite-example checking:

1. Derive the logical-origin/region invariants from accepted allocation and port-history
   construction, and prove general body lowering commutes with relocation of instructions,
   counters and returned exports. The computed counter-room theorem is now available, but
   the general positioned body is not yet constructed by that theorem. Production's
   statically single-trip import behavior also still needs its reference-rule integration.
2. Integrate loops and retained calls, nested choices/guards, returned family/port contexts
   and generated symbolic selectors in the common recursive lowering walk; carry it to the
   uniform whole-file scope, capacity, allocation and quantum endpoint.

M1-M4 retain their stated contracts. M6-M8 remain the separate implementation, parser and
raw-text refinement boundaries. The new protocol-width proofs do not close those boundaries.

The example dependency cleanup separates `MixedLoopRecordsCore` (reusable lowering, resource,
record-history and caller-context proofs) from `MixedLoopRecords` (the public re-export plus
finite whole-file quantum regressions). Existing qualified declaration names and signatures
are preserved. `LoopRecordReentry` now imports the core directly. No quantum regression or
proof gate was deleted; those tests remain in the original public module and review script.
This removes the unrelated physical-backend dependency from the returned-context test build.

Validation: all 35 new proof gates are accepted with standard Lean axioms only, accounted for
in `compiler/_scratch/m5-relocation-proof-audit.txt`. The relocation/slot/example build passes
3,884 jobs in `m5-relocation-core-final.log`; the returned-context integration after the
example split passes 3,903 jobs in `m5-context-core-final.log`. These are targeted builds,
not a full-repository build. Full OCaml tests pass in `m5-relocation-tests-final.log`.
The corpus check in `m5-relocation-corpus.log` preserves all 26 positive artifacts and all five
negative controls. Fresh ScopedLoopParents Lean/QEC exports match the saved files by SHA256.
Touched Lean-file width/whitespace/null-byte checks, proof-escape scanning, scoped Git
whitespace checks and review-script parsing pass. No files were staged, committed or pushed.

The original public MixedLoopRecords module also passes a fresh targeted build: 4,019 jobs
in `compiler/_scratch/m5-mixed-compatibility-build.log`, including all four retained quantum
regression gates. Earlier direct-check attempts encountered missing cached dependencies;
the successful build regenerated them. The prior broader integration log encountered
concurrent SystemSurgery proof edits; those errors were subsequently fixed outside this work.

### M5 progress: unmasked single trips and constant record exports, 2026-09-10

`SingleTripLoop.lower` now constructs a checked retained `forRange` result when the folded
trip count is exactly one. It lowers the body against the original imported ports and records,
checks binder hygiene for imports, configuration and all four allocation positions, and keeps
the original loop binder and bounds in the emitted program. `Result.correct` derives the whole
loop replay and returned `FamilySparseContext.Invariant` from accepted body lowering. Histories,
next-iteration room, effect-masked entry, and manually positioned body results are not inputs.
The enclosing resource positions are obtained by substituting the actual lower bound into the
body exit. `Result.decoding` connects the constructed loop syntax to its target execution tree.

Applying the rule to the actual `ScopedLoopParents` source exposed a further missing case:
`SymbolicLoopRecords.resolve` previously required a positive affine stride even for one trip.
Consequently it refused the definite constant output `c[0]`. The new `single` rule evaluates
each source index at the sole iteration and follows the existing newest-first site order.
`single_sound` and the updated `lookup` prove exact latest-writer semantics, including arbitrary
index expressions and runtime outcome histories. An uncertain matching write still refuses the
read; it cannot fall through to a stale imported record. Repeated iterations keep the existing
checked affine rule. No existing theorem signature or proof gate was removed.

`SingleTripParents.whole_source` constructs the replay for the full saved source, including the
initial T preparation, for every natural parameter value and every expansion fuel. The returned
context reserves 2 logical blocks, 43 physical workspace qubits, 36 syndrome bits and 6 record
bits. Its constant `c[0]` selector denotes `(4,6)`, the imported logical port remains available,
and the newly prepared port returns the production uncertainty barrier. Further controls cover
captured imports, nonzero singleton bounds, refusing to misclassify zero/multiple trips,
newest constant writes, and refusing uncertain or unsupported repeated constant writes.
The actual saved QEC artifact has a separate quantum regression in `SingleTripParentsQuantum`;
this is kept separate from the reusable context proof and does not assert general OCaml
implementation refinement. `certificate_generated` ties the selected certificate to the actual
whole-file certifier, rather than accepting a certificate as an input. `correct` relates the
saved source and target instruments for every natural parameter value and every sufficiently
large expansion budget/fuel, using 14 physical data wires for the two Steane blocks. The 43
temporary surgery workspace qubits are a separate allocation resource. The negative control
removes the explicit helper `|+>` preparation and proves that file certification refuses it.

The production regression now checks nonzero bounds for both ascending forms, empty loops in
all three source forms, nested origins, and the existing 2,340 relocation cases. Empty-loop
logical capacity is checked at the declared `LogicalAncilla` family: the syntactic touched-patch
count in `ftotals.t_qubits` is a different statistic and is not the allocation boundary.

This closes the standalone single-trip import/context case and the constant singleton record
lookup omission. It does not close M5 or narrow its finish line. Remaining work is:

1. General accepted-body relocation and origin/region invariants, including instruction and
   export relocation for repeated and nested loops. Counter envelopes alone do not establish it.
2. A common recursive lowerer that threads returned family/port contexts through arbitrary
   supported loops, retained calls, choices, guards and symbolic selectors; then its uniform
   whole-file scope, capacity, allocation and quantum theorem. The new singleton rule is a
   checked building block and is not yet dispatched by `RecursiveChoice.lower`.

M1-M4 keep their documented contracts; M6-M8 remain separate implementation/parser/raw-text
refinement boundaries.

Validation: the combined targeted Lean build passes 4,058 jobs in
`compiler/_scratch/m5-single-trip-final-success.log`. All 37 new proof gates are accepted with
standard Lean axioms only: five in `SingleTripLoop`, one for singleton record soundness,
21 in `SingleTripParents`, and ten in `SingleTripParentsQuantum`. The exact names and axiom
reports are saved in `m5-single-trip-proof-audit.txt`. Existing affine/mixed-record and returned
context proofs also pass with their original signatures. This is not a full-repository build.

The full OCaml test suite passes in `m5-single-trip-ocaml-final.log`, including the added
nonzero/empty-loop controls. Corpus regeneration in `m5-single-trip-corpus.log` compiles all
31 inputs, preserves all 26 positive artifacts, and retains five negative controls. Fresh
ScopedLoopParents Lean and QEC exports match the saved files by SHA256. Changed-source
proof-escape/formatting checks, scoped Git whitespace checks and review-script parsing pass.
No files were staged, committed or pushed in this checkpoint.

### M5 progress: accepted scoped operands to complete measurement replay, 2026-09-10

`ScopedPortRelocation` retains an allocation depth on each preparation export. Its preparation
constructor handles arbitrary arity, including all three CCZ ports; barriers keep their existing
uncertain-write semantics. Erasure recovers the old symbolic lookup exactly. The new factor
lowering preserves the existing source grounding while carrying the depth used by production
`shift_lanc`. Successful lookup derives membership in the original preparation exports.

`lower_move`, `list_move`, and `list_stages` prove that compilation commutes with logical
relocation, including any finite sequence of nested shifts. These equalities include failure
results: relocation cannot bypass an unknown comparison or an uncertain newer write.
`prepare_bounds` derives per-origin bounds from the generated preparation exports. `relocation`
then derives origin separation and exact parent demand from successful operand compilation,
bounded preparation exports, separated allocation intervals, and the caller reservation.
No operand alias relation or target-region certificate is supplied separately.

`ScopedSurgeryLowering.lower` constructs a result from the source operands. Its `Result.checked`
proves the complete emitted merge/extract/decode/split protocol passes the protocol checker,
using the original scope-aware width expression. `Result.measurement` constructs the source
measurement replay from current scoped bindings; a successful protocol check, factor-matching
equation, or execution derivation is not an input. Local code/commutation/logical bounds and
fresh resource floors remain explicit premises, as in the existing local compiler rules.

`ScopedLoweringParents` extracts the measurement operands from the actual saved source and
reconstructs the actual saved target operands from the T/Y preparation exports. It derives
the exact parent footprint and checks the generated protocol for every loop-index value.
Controls cover shadowing with a newer origin, all CCZ ports, barriers after relocation, and
two nested relocation stages. A checked counterexample shows that erasing the origins before
relocation makes the actual example's imported and new operands alias.

This closes the operand-origin/relocation bridge and its local measurement replay connection.
M5 remains open: allocation-ledger bounds/separation/reservation still need to be maintained by
the common recursive compiler, alongside relocation of complete body instructions, resource
positions and returned exports. General loop/call/family-context dispatch and the uniform
whole-file theorem remain outstanding. Existing theorem signatures and proof gates are intact.

Validation: the combined targeted Lean build passes 4,051 jobs in
`compiler/_scratch/m5-scoped-origin-integration.log`, including the prior single-trip quantum
regression. All 36 new proof gates use standard Lean axioms only; their names and axiom reports
are recorded in `m5-scoped-origin-proof-audit.txt`. Production `scoped_parents` passes the
nonzero/empty/nested-loop controls and all 2,340 relocation cases. The corpus check compiles
31 inputs with all 26 positive artifacts unchanged and all five negative controls preserved.
Fresh ScopedLoopParents Lean/QEC exports match the saved files by SHA256. New-file formatting,
encoding and proof-escape checks and review-script parsing pass. These are targeted checks;
no full-repository build, commit or push was performed in this checkpoint.

### M5 progress: generated allocation contexts and interleaved reservations, 2026-09-10

The prior one-interval-per-depth interface was too coarse for interleaved reservations.
`OriginAllocationLedger` retains each reservation's depth and band separately. Coverage and
separation are preserved by preparation, including uncertain preparations, and coverage survives
arbitrary nested relocation stages. Placing a local region beyond the imports derives separation
for every subsequent cutoff and a bound on every relocated reservation. Exact operand parent
counts follow from accepted lookup and this ledger. The earlier interval interface remains
available with its original contract; it is not a requirement of the new context.

`ScopedAllocationContext.State` carries scoped ports, parametric record families, the logical
allocation position and the reservation ledger together. `Allocated.lowerPrepare` derives its
allocation invariant from accepted source preparation lowering. Preparation, scalar writes,
family writes, entering a fresh local region and placing that region have checked state
transitions. `Invariant.prepare/write/writeFamily` connect those operations to the existing
family-context semantics, including either guarded outcome. `Invariant.factors/selector` use
the same context for operand and record lookup. A skipped CCZ preparation reserves three slots
without making any of its ports available as a definite producer.

`ScopedAllocationSurgery.checked/measurement` consume the generated allocation invariant
directly. No per-depth interval function, supplied target-region certificate, or assumed
protocol acceptance is required. `OriginAllocationContext` obtains the T/Y preparation nodes
from the saved source AST, derives both entry and placed ledgers, reconstructs the saved target
operands, and checks the generated surgery protocol for every loop index. A kernel proof
refutes convex separation for the interleaved ledger control. The production regression also
compiles nested interleaving and verifies individual reservations `(1,0,1), (2,1,2), (1,2,3)`,
the actual selected parents `0,2`, and the exact extraction width. This is a proof-interface
limitation repaired in Lean, not a newly discovered OCaml miscompilation.

M5 remains open. These constructors are not yet the common recursive source walk. Complete
body instruction/resource relocation, loop/call return integration (including scope barriers
and reservation summaries before reusing depths), and the uniform whole-file theorem still
need to use them. `Allocated.enter` explicitly requires imported reservation depths to be at
or below its cutoff; no theorem currently asserts that arbitrary loop returns establish it.
The ledger's placement theorem establishes allocation facts, not by itself a quantum state
renaming theorem. Existing semantic and allocation contracts are not weakened.

Validation: all 42 new proof gates pass with standard Lean axioms only; the exact names and
axiom reports are in `compiler/_scratch/m5-allocation-ledger-proof-audit.txt`. The combined
targeted build passes 4,035 jobs in `m5-allocation-ledger-integration.log`, including the prior
single-trip quantum and mixed-loop regressions. The formatting-only follow-up also passes.
The full OCaml suite passes in `m5-allocation-ledger-tests.log`; its production scope test
includes the new interleaving case and all 2,340 relocation controls. Corpus regeneration
compiles all 31 inputs, leaves all 26 positive artifacts unchanged, and preserves five negative
controls. Fresh ScopedLoopParents Lean/QEC exports match the saved files by SHA256. New-file
formatting, encoding, proof-escape checks and review-script parsing pass. No full-repository
build, staging, commit or push was performed in this checkpoint.

### M5 progress: scoped loop return and sibling allocation, 2026-09-10

`ScopedLoopReturn.close` now returns one logical reservation at the caller's depth, together
with the exact production port-barrier summary and parametric record family. Caller origins
and reservations remain intact. `bindings` proves equality with the bindings returned by
`CompiledLoopContext.close`; this is not an independently specified replacement context.
`allocated`, `depths` and `reenter` establish the allocation invariant and the imported-depth
condition required before reusing a completed loop's depth for a sibling. The retained ledger
includes the entire loop envelope, including unused branch slots, rather than only active ports.

The terminal allocation position is derived from the actual substituted slot expression.
Both exact and constant-folded slot expressions are supported. Empty and reversed ranges have
zero trip count; the summary may contain a zero-width reservation. `body_reservation` combines
an actual body bound certificate with the body's maintained allocation invariant to place
every local reservation within that returned envelope, including nested origins and skipped
preparations. Its body invariant remains an explicit input until the common compiler walk
maintains it automatically. Placement here is allocation arithmetic, not a quantum renaming proof.

`ScopedLoopCorrect.correct` derives a retained-loop replay, the semantic return with all four
resource floors, and the matching scoped allocation/semantic context from accepted positioned
body lowering. It does not take successful replay, returned histories, returned ledger validity,
or returned binding correctness as premises. Existing body acceptance, local semantic conditions,
binder hygiene, iteration room and incoming contexts remain explicit. The endpoint supports
ordinary folded production slots as well as the unnormalized slot constructor.

`OriginLoopReturn` instantiates the joint endpoint on the actual saved LoopGap source for every
natural parameter and execution fuel. Both preparation branches reserve space, the returned
ledger covers `[0, 2*n)`, and the next saved preparation starts at `2*n`; its resolved operand
matches the actual exported merge parent. Its body-bound certificate is computed by
`LoopBodyLowering.lower`, and all local reservations are bounded by the returned envelope.
A negative proof shows why the unmodified nested ledger cannot satisfy the sibling-entry
imported-depth condition. Production tests cover sibling loops for n = 0, 1, 2, 5, check selected
parents, extraction widths and nonoverlapping executed allocation bands, and retain the earlier
nested/interleaved controls.

The production review also records an existing conservative refusal: a repeated body that
prepares an ancilla may reject an imported-ancilla read as a loop-carried overwrite. The test
checks that exact refusal; it does not convert rejection into a correctness claim or narrow the
intended language silently. Accepted sibling controls use a data operand within the repeated
body and preserve the caller ancilla across both loop returns.

M5 remains open. The scoped loop-return constructor and its joint correctness connection are
now proved, but the general recursive loop/call dispatcher must use them. Full body instruction,
resource and export relocation into symbolic slots, automatic maintenance of the scoped body
invariant through the common walk, and the uniform emitted whole-file endpoint remain needed.
In particular, these return theorems do not eliminate the accepted positioned-body premise or
prove that every nested temporary coordinate context already satisfies a global invariant.
M1–M4 and the separate M6–M8 OCaml/parser/raw-text boundaries retain their existing status.
Validation: the combined Lean build passes 4,068 jobs, including OriginLoopReturn and the
existing SingleTripParentsQuantum and MixedLoopRecords regressions, in
`compiler/_scratch/m5-loop-return-integration.log`. All 31 new proof gates are accepted with
standard Lean axioms only; their exact reports are in `m5-loop-return-proof-audit.txt`. The
full OCaml suite passes (`m5-loop-return-tests.log`), including the new sibling and conservative
refusal controls and all 2,340 relocation cases. The corpus check compiles 31 inputs, preserves
all 26 positive artifacts and all five negative controls (`m5-loop-return-corpus.log`). Fresh
LoopGap Lean/QEC exports match the saved files by SHA256. New-file formatting, encoding,
proof-escape checks and review-script parsing pass. No full-repository build, staging, commit
or push was performed in this checkpoint.

### M5 progress: scoped contexts from the accepted recursive walk, 2026-09-10

`ScopedLoweringBounds.accepted` proves that every newly exported prepared port lies between
the incoming and outgoing logical allocation boundaries. Its induction follows the actual
accepted `RecursiveChoice.Lowered` derivation through local lowering, sequences, embeddings,
parameter choices and runtime guards. Both guard forms weaken only their generated prefix;
sequence composition retains the original suffix. No assumed prepared-port bound is needed.

`ScopedRecursiveContext.lower` wraps that same executable lowering call. Its `acceptance`
theorem proves equal success status with the underlying call at the constructed entry; it does
not introduce a stricter source fragment. Incoming scoped ports are erased for existing lookup,
while their original tags are retained in the returned state. Only new exports receive the
current lexical depth. The new fragment contributes one aggregate reservation from its actual
entry to exit, preserving the caller's individual reservations. Aggregation is valid here
because the underlying fragment cannot introduce retained nested loop/call scopes; it does not
reintroduce the invalid one-convex-interval-per-depth requirement across an interleaved ledger.

`Result.allocated` now constructs the body's allocation invariant directly from accepted
lowering and the incoming invariant. `Result.correct` constructs the replay, full sparse
resource context, matching scoped semantic/allocation context, and branch histories. New
scalar record writes are prepended to the original record families using the actual generated
histories. Returned histories, target acceptance, export bounds and allocation validity are
conclusions, not supplied premises. `Result.decoding` connects its unchanged emitted syntax
to the target execution tree. Initial semantic contexts, local code/operand conditions and
freshness retain their existing explicit contracts.

`RecursiveOrigins` checks the saved GuardNestedChoice source for every natural parameter and
execution fuel. All seven logical slots are reserved, conditional ports remain uncertain,
and the final definite preparation resolves to slot six. The saved imported-T/fresh-Y body
preserves caller depth zero and assigns depth one only to the new export, with ledger bands
`(1,[1,2))` and `(0,[0,1))`. The LoopGap body now obtains its allocation invariant from this
compiler wrapper; combining it with the generated bound certificate closes the previously
manual body-invariant input in that example's all-reservations theorem. The actual final
MixedLoopRecords measurement keeps the earlier family, resolves the newest c[3] write for
every n, and preserves the unrelated m[0] binding.

This closes automatic scoped allocation/context construction for the forms already accepted
by the recursive walk. M5 remains open: general loop/call dispatch must carry the new state;
complete body instructions, resource positions and exports must be relocated into their
symbolic slots; and a uniform whole-file endpoint must connect that common compiler to the
emitted QEC file. Existing flattened operand/record lookup has not been replaced by this
wrapper: family selector synthesis and origin-aware operand emission still require integration
there. This checkpoint does not assert a quantum renaming theorem, support for every source
form, or OCaml/parser correctness. M1–M4 and M6–M8 retain their recorded status.
Validation: the combined targeted Lean build passes 4,083 jobs in
`compiler/_scratch/m5-recursive-origins-integration.log`, including RecursiveOrigins,
SingleTripParentsQuantum and MixedLoopRecords. All 36 new proof gates pass with standard Lean
axioms only; exact reports are in `m5-recursive-origins-proof-audit.txt`. The new context module
also passes LSP diagnostics. The full OCaml suite passes (`m5-recursive-origins-tests.log`).
Corpus regeneration checks all 31 inputs, leaves 26 positive artifacts unchanged and preserves
five negative controls (`m5-recursive-origins-corpus.log`). Fresh GuardNestedChoice Lean and
QEC exports match their saved artifacts by SHA256. New-file formatting, encoding, proof-escape
checks, review-script parsing and scoped diff checks pass. No full-repository build, staging,
commit or push was performed in this checkpoint.

### M5 progress: complete syntax relocation and decoded surgery, 2026-09-10

`ProgramRelocation.program` implements all four production resource shifts over every QEC
statement and retained program constructor. Logical operands and record/syndrome selectors
respect their origin-depth cutoffs. Physical allocations, explicit plus preparation, logical
state/magic delivery, extraction destinations/workspace, split yields, rotation bands and
the four hidden call bases all move in their respective namespaces. Loop structure, source
indices, preparation species, symbolic rotation parameters and code names remain explicit.
The protocol-instructions and read-prefix theorems prove that relocation commutes with the
complete eight-instruction surgery block and its continuation.

`RelocatedSurgery.checked_scoped` checks the actual relocated temporary protocol. Parent width
is derived from accepted scoped operand lowering and the allocation ledger, without an assumed
width equality or an assumed successful protocol check. `measurement` constructs source replay
for this protocol. `RelocatedSurgerySyntax` accounts for the target decoder's zero call frame:
it transfers the measurement match without changing source records or grounded operands and
constructs the decoding derivation for the exact shifted instruction list and continuation.
The merged block must have a name distinct from the logical resource family, as in existing
local lowering. This is a syntax/measurement connection, not a quantum renaming theorem.

`compiler/test/program_relocation.ml` exports the actual composition of production OCaml shift
functions on saved ScopedLoopParents, GuardNestedChoice and CallReturn programs/gadget bodies,
plus controls covering every statement form, origin cutoffs and short/full call argument lists.
`RelocatedProgram.production_agrees` kernel-checks exact AST equality for all 48 symbolic cases
with no axioms. These are finite implementation regressions, not universal OCaml refinement.
The Steane example additionally derives relocated protocol validity for every natural loop
index, proves equality with the saved operands and evaluated resource bands, constructs exact
target decoding, and rejects an incorrect helper-preparation band for every index. No loops
are unrolled to establish the uniform protocol facts.

M5 remains open: origin-aware leaf operand emission and symbolic family selector synthesis
must replace the flattened lookups inside the common recursive compiler; retained loop/call
dispatch must thread scoped states and use the complete relocation transform; and its uniform
whole-file endpoint must construct all corresponding replay/decoding receipts automatically.
The new measurement theorem still takes the positioned semantic entry context and explicit
local code, commutation, logical-bound and resource-freshness conditions. M1–M4 retain their
completed contracts, and the M6–M8 raw-file/coverage/OCaml implementation boundaries remain open.

Validation: the targeted integration build succeeds with 4,088 jobs, including RelocatedProgram,
RecursiveOrigins, SingleTripParentsQuantum and MixedLoopRecords, in
`compiler/_scratch/m5-program-relocation-integration.log`. All 26 new proof gates pass with
standard Lean axioms only; exact reports are in `m5-program-relocation-proof-audit.txt`.
The new modules also pass LSP diagnostics. The full OCaml suite passes
(`m5-program-relocation-tests.log`); corpus regeneration checks all 31 inputs, preserves the
26 positive artifacts and five negative controls (`m5-program-relocation-corpus.log`). A fresh
production relocation export matches the saved fixture by SHA256. The repeatable review script
now regenerates and compares this fixture and builds its theorem. Handwritten Lean formatting,
encoding, proof-escape scans, review-script parsing and scoped diff checks pass. No full-repo
build, staging, commit or push was performed in this checkpoint.

### M5 progress: origin-aware leaf emission and scoped sequences, 2026-09-10

`ScopedLeafLowering.leaf_erase` refines the original local leaf for every source AST. It retains
prepared-port origins through ordinary/Pauli measurement, frames, conditional frames and
symbolic rotations, while preserving preparation species and all source-index checks. Its
acceptance theorem proves exactly the old leaf's success/refusal boundary when the configured
logical family is `LogicalAncilla` and the flat input ports are the scoped ports' erasure.
`upgrade` constructively recovers the tagged operation from an accepted old leaf. This is an
operand refinement; conditional-frame selection still uses the existing scalar record lookup.

`ScopedLeafEmission.lower` uses this path to construct its emitted instructions and next
resource positions. Surgery uses `LogicalRelocation.width`, so allocation origins influence
both syndrome demand and physical workspace. General endpoint theorems show that emitted
extraction/workspace/outcome bands stop exactly at those next counters. The returned context
preserves caller origins and record families, adds the new exports at the current depth and
constructs its allocation invariant from the entry invariant. These invariants and widths are
conclusions. Its measurement result constructs scoped operand acceptance, exact instructions,
relocated target decoding and the protocol check from explicit local code/operand/freshness
conditions and the allocation ledger.

`ScopedSequenceLowering.lower` now threads these returned bindings and positions into each
following leaf. It constructs a typed lowering derivation along with its output; callers do
not provide that derivation. Source induction proves allocation validity, allocation ordering
and preservation of the original port, reservation and record-family suffixes. This is the
new local sequence path for subsequent recursive integration, not a claim that the older
RecursiveChoice dispatcher already uses it.

`ScopedLeafParents` compiles the actual saved ScopedLoopParents Y preparation and subsequent
measurement, both individually and as the complete source loop body. It derives the imported
origin zero and fresh origin one without supplying a temporary operand list. For every index
environment the result reserves 36 parent-syndrome bits, 43 physical workspace qubits and six
outcome bits. A kernel theorem shows the erased-origin old local rule gives only 18 syndrome
bits on this same operation. The generated protocol equals the previous verified template,
its relocated protocol passes for every loop index, and the complete emitted body has a
decoding derivation including its Y-state preparation and measurement. The saved OCaml output
already contains the correct parent count; this closes the discrepancy in the new Lean local
emission path rather than reporting a new production OCaml bug.

M5 remains open. The scoped sequence path needs its joint quantum/context induction and must
replace the local branch inside retained guard/choice/embedding/loop/call dispatch. Symbolic
family selector synthesis and selector-origin tracking are still needed; preserving record
families in a returned context alone does not provide them. Finally the common whole-file
endpoint must construct replay, emitted decoding and allocation histories together. The new
allocation/decoding facts do not by themselves prove arbitrary quantum-state renaming or full
source semantics. M1–M4 keep their completed contracts and M6–M8 remain open.

Validation: the targeted Lean integration build passes 4,092 jobs, including ScopedLeafParents,
RecursiveOrigins, SingleTripParentsQuantum and MixedLoopRecords, in
`compiler/_scratch/m5-scoped-leaf-integration.log`. All 41 new proof gates pass with standard
Lean axioms only (`m5-scoped-leaf-proof-audit.txt`); final LSP diagnostics also pass. The corpus
check preserves all 26 positive artifacts and five negative controls across 31 inputs
(`m5-scoped-leaf-corpus.log`). Fresh ScopedLoopParents Lean/QEC exports match the saved artifacts
by SHA256. Targeted OCaml scoped-parent controls pass (`m5-scoped-leaf-ocaml.log`); the full OCaml
suite passed in the preceding checkpoint and no OCaml implementation was changed here. The
repeatable review script imports/builds the new regression. Handwritten Lean width/encoding
checks, proof-escape scans, review-script parsing and scoped diff checks pass. No full-repository
build, staging, commit or push was performed in this checkpoint.

### M5 progress: generated record origins and conditional emission, 2026-09-10

`ScopedRecordOrigins` carries a producer depth alongside each retained record export. Its
scalar resolver preserves newest-writer order, rejects uncertain/ambiguous writes and proves
agreement with the existing record-family history semantics. Relocation moves local producer
bands while preserving imported bands, and selector synthesis commutes with the actual QEC
selector relocation. Encountering a retained loop family still causes an explicit refusal;
this module does not yet implement symbolic inversion of family indices or skip such families.

`ScopedRecordContext.Context` ties every origin-tagged export to the actual returned record
list by an erasure equation. `generated` constructs this context by structural recursion over
the accepted scoped sequence receipt. New scalar writes receive the current depth; original
imports and family entries retain their tags and order. `ScopedRecordWrites.measurement`
proves that the actual relocated measurement's final-pair write establishes the generated
context's tracking invariant. The output history is a conclusion, not a theorem input. Its
endpoint proof explicitly requires positive code distance to justify natural subtraction in
translating the final two-bit outcome band.

`ScopedConditional.lower` constructs a typed result directly from source index lowering,
record-origin lookup and scoped operand lowering. The result emits the actual conditional
frame instruction, including the selector's producer depth. `Result.move` preserves acceptance
under simultaneous record and logical relocation; `instruction_move` proves exact syntax
agreement with `ProgramRelocation.statement`. `Result.atomic` and `Result.decoding` construct
the target decoder receipt. `Result.replay` constructs source replay from the incoming port
scope, family/data-name agreement and record history, for arbitrary cursor lists. Neither
selected-record equality nor grounded operand equality is an extra premise.

`ScopedRecordSelectors` uses accepted lowering of the actual ScopedLoopParents preparation
and measurement to derive the producer context and the saved pair after arbitrary relocation.
It checks imported selectors, uncertain-write refusal and the final MixedLoopRecords scalar
write above a retained family. Its actual final source conditional compiles through the new
selector path; the selected band agrees with the saved OCaml output for every natural n, and
the moved instruction has a decoding receipt for every environment, gadget table and fuel.
A regression also exposes the old Lean local emitter's depth-zero selector: moving that local
fragment by seven still selects (4+2n,6+2n), whereas its moved producer requires
(11+2n,13+2n). The new path retains the producer origin and selects the latter pair. This is a
counterexample to the older Lean local relocation path, not a new production OCaml failure.

M5 remains open. The new conditional path must be threaded into the common scoped sequence
and retained branch/loop/call dispatcher together with the joint quantum/context induction.
General symbolic family-selector synthesis remains unsupported here. The common whole-file
endpoint still has to construct source replay, emitted decoding and allocation histories
uniformly. M1–M4 retain their completed contracts; M6–M8 remain open. These component results
do not establish a literal OCaml implementation refinement or all-file correctness.

Validation: the targeted Lean integration build passes 4,097 jobs, including
ScopedRecordSelectors, ScopedLeafParents, SingleTripParentsQuantum and MixedLoopRecords
(`compiler/_scratch/m5-record-origins-integration.log`). All 45 proof gates in the five new
modules pass with standard Lean axioms only (`m5-record-origins-proof-audit.txt`). Final LSP
diagnostics pass. Corpus regeneration checks 31 inputs: all 26 positive artifacts remain
identical and the five negative controls remain untouched (`m5-record-origins-corpus.log`).
Fresh MixedLoopRecords Lean/QEC exports match the saved artifacts by SHA256
(`m5-record-origins-export-hashes.txt`). OCaml latest-writer and affine-loop record tests pass,
including ambiguity/range refusal controls (`m5-record-origins-order.log` and
`m5-record-origins-affine.log`). The review script now builds the new regression. Handwritten
Lean width/encoding checks, proof-escape scans, script parsing and scoped diff checks pass.
No full-repository build, staging, commit or push was performed at this checkpoint.

### M5 progress: record-aware sequences and automatic emitted decoding, 2026-09-10

`ScopedSequenceRecords.lower` now compiles local sequences with the generated record-origin
context carried as part of its dependent state. It reuses scoped leaf emission and invokes
`ScopedConditional.lower` against the context returned by previous statements. The ordinary
leaf constructor requires `Plain`, which excludes legacy depth-zero conditional operations;
conditional frames have their own origin-aware constructor. A detached record list cannot be
substituted for the returned context. Original imported families and origins survive every
step. Allocation preservation and the exported record suffix follow by source induction.
The earlier sequence API remains available for existing proofs; retained recursive dispatch
has not yet switched to the new record-aware entry point.

`Lowered.executeRecords` computes the actual record updates associated with compiled
measurements, using their relocated decoded final pairs. `leaf_tracked` and `Lowered.tracked`
prove these updates establish the compiler's returned record context from its incoming
tracking invariant, positive code distance and a local producer depth above the relocation
cutoff. No output history or per-statement tracking invariant is supplied. This is the record
component of context propagation, not yet the complete quantum/active-port induction.

`ScopedLeafSyntax` constructs decoding for every relocated plain leaf: explicit T/CCZ/Y
allocation and delivery, ordinary/Pauli measurement, frame and symbolic rotation. It preserves
the rotation's emitted workspace and outcome endpoints. `ScopedSequenceSyntax` composes these
receipts with the origin-aware conditional receipts directly from the accepted sequence.
`Lowered.decoding` supplies the complete target derivation; `Lowered.expands` and `sufficient`
prove exact decoding and stability for all syntax budgets above the computed bound and every
call budget. The tree, instructions, placement and budget are outputs of this construction,
not assumptions about an independently supplied QEC body.

`ScopedRecordSequence` extracts the actual final measurement and conditional together from
MixedLoopRecords and compiles them in one call. The compiler generates the same final record
context and origin-one consumer as the preceding checked local example, preserves the older
family, and proves the consumer lookup from the generated output history. Its entire emitted
sequence decodes for arbitrary parameter environments and resource offsets; any syntax budget
at least four suffices. The regression also shows that the old conditional operation cannot
enter the plain-leaf constructor. The actual saved ScopedLoopParents T/Y loop body compiles
through the same path, reproduces the earlier emitted instructions and obtains whole-body
relocated decoding automatically.

M5 remains open. The remaining joint induction must propagate active prepared-port/quantum
contexts along this record-aware path, then join retained guards, choices, embeddings, loops
and calls in the common dispatcher. Symbolic family-selector inversion and the common
whole-file endpoint are still outstanding. M1–M4 retain their completed contracts and M6–M8
remain open; the local sequence result is not a whole OCaml compiler refinement.

Validation: the targeted integration build passes 4,101 jobs, including ScopedRecordSequence,
ScopedRecordSelectors, SingleTripParentsQuantum and MixedLoopRecords
(`compiler/_scratch/m5-record-sequence-integration.log`). All 24 new proof gates pass using
standard Lean axioms only (`m5-record-sequence-proof-audit.txt`); final LSP diagnostics pass.
Corpus regeneration again checks all 31 inputs, preserves all 26 positive artifacts and
leaves the five negative controls untouched (`m5-record-sequence-corpus.log`). The preceding
checkpoint's fresh MixedLoopRecords export and targeted OCaml record controls remain valid;
no OCaml implementation or fixture was changed here. The review script builds the new
regression. Handwritten width/encoding checks, proof-escape scans, script parsing and scoped
diff checks pass. No full-repository build, staging, commit or push was performed.

### M5 progress: generated active cursors and placed preparation replay, 2026-09-10

`ScopedPreparationHistory` constructs the actual port-write history of a relocated
preparation. Its shape theorem ties that history to the compiler's exact origin-tagged
exports, and its semantic theorem handles arbitrary port counts, including all three CCZ
ports. Every new port moves by the logical offset; previously imported ports are untouched.
The same theorem handles certain/taken flags: a skipped preparation performs no active write,
while its uncertain exports remain lookup barriers. Expression reassociation is proved at
the history level rather than assuming shifted CCZ endpoint expressions are syntactically
identical.

`ScopedCursorContext.Invariant` joins the placed source index/placement scope, active prepared
ports, origin-tagged record history, logical reservation cursor and family names. `leaf`
propagates all these components through the actual accepted leaf. Its port-prefix theorem
uses the compiler's returned bindings, and `update_records` agrees with the previously proved
relocated measurement updates. The reservation equation includes the logical offset and exact
preparation arity.

`ScopedSequenceContext` defines the full cursor execution of the accepted record-aware
sequence. `Lowered.context` and `contexts` prove the generated final cursor invariant from
only the incoming invariant, positive code distance and local relocation depth. Intermediate
active ports, records and reservation cursors are computed by the sequence; they are not
proof inputs. `execute_records` connects this combined execution to the earlier record-only
history proof. Allocation preservation remains available from the same compiler receipt.

`ScopedPreparationReplay.matched` connects every accepted source T/Y/CCZ preparation to the
published ideal preparation matcher for its actual relocated emitted action. Source-index
lowering, the exact delivered band, species, family and active-port update are derived from
the accepted result and the incoming joint invariant. No supplied source/target matching atom
or delivery-band equality is required. Other quantum leaf matches and their resource/freshness
induction still need to be joined to this path.

`ScopedCursorSequence` compiles the actual saved CCZPort preparation followed by measurement
as one sequence. For every environment and resource offset it derives the joint output
context, checks all three source ports 7/8/9 at the corresponding moved logical positions,
preserves unrelated ports and checks the measurement's final record pair. Its preparation
matcher is constructed from the actual source preparation. Negative controls reserve three
slots for a skipped CCZ while preserving active addressing and refusing lookup through its
barrier exports. These controls do not claim that the retained-guard dispatcher is integrated.

M5 remains open. Full source replay still needs measurement/frame/rotation matching and
resource/freshness conditions composed with the generated cursor histories. The retained
choice/guard/embedding/loop/call dispatcher, symbolic family-selector inversion and common
whole-file quantum endpoint remain outstanding. M1–M4 keep their completed contracts and
M6–M8 remain open; the joint classical cursor induction is not the complete quantum theorem.

Validation: the targeted Lean integration build passes 4,107 jobs, including ScopedCursorSequence,
ScopedRecordSequence, SingleTripParentsQuantum and MixedLoopRecords
(`compiler/_scratch/m5-cursor-context-integration.log`). All 24 new proof gates pass with
standard Lean axioms only (`m5-cursor-context-proof-audit.txt`), and final LSP diagnostics pass.
The OCaml surgery suite passes 33 Choi-channel cases, CCZ port mapping, state preparation,
descriptor, malformed-code, alias and mutation controls (`m5-cursor-context-surgery.log`).
A fresh aggregate export matches saved AllFixtures.lean by SHA256
(`m5-cursor-context-export-hash.txt`), covering 28 original ASTs and 34 mutations plus 10
export refusal controls. Corpus regeneration preserves all 26 positive artifacts and five
negative controls across 31 inputs (`m5-cursor-context-corpus.log`). The review script builds
the new regression. Width/encoding, proof-escape, script parsing and scoped diff checks pass.
No full-repository build, staging, commit or push was performed.

### M5 progress: generated sequence replay and resource histories, 2026-09-10

`ScopedSequenceReplay.Lowered.replay` now constructs a source replay derivation from an
accepted `ScopedSequenceRecords.Lowered` receipt. It covers every accepted local sequence,
including empty cursor lists, preparations, both measurement forms, frames, symbolic rotations
and origin-aware conditional frames. Intermediate source scopes, active-port histories, record
histories, allocation ledgers and reservation cursors are derived by induction. No intermediate
matcher or replay derivation is a caller input. `Lowered.replay_accepted` additionally proves
that the independent executable replay producer accepts the generated source/target pair for
nonempty incoming cursor lists. Exact emitted decoding and sufficient-fuel stability use the
same receipt through `ScopedSequenceSyntax`.

The supporting obligations are checked as follows:

- `ScopedResourceWindows` derives all four emitted allocation windows and their final-capacity
  checks; `ScopedResourceContext` propagates earlier resource floors and record ceilings and
  derives freshness of each new measurement's outcome pair. Imported logical reservations
  remain imports when local reservations are added.
- `ScopedMeasurementReplay` derives logical-index bounds from accepted scoped factor lookup,
  then constructs ordinary/Pauli measurement matchers using actual moved surgery, source
  destinations, factor grounding and fresh records.
- `ScopedFrameReplay` derives ordinary and conditional frame matchers, including the actual
  moved producer selector. `ScopedRotationReplay` derives rotation matching with exact sign,
  exponent, magic cost, rounds, axis and translated workspace widths.
- `ScopedLeafReplay` joins these matchers with preparation replay and proves that accepted
  plain leaves are source leaves. Legacy conditional leaves cannot enter this constructor.

Initial context/resource/allocation invariants remain explicit inputs. Local admissibility
conditions are also explicit: nonempty measurement axes, merged declarations and commutation;
rotation ordering/nonempty/commuting conditions; positive code k/d and family-name separation.
These results do not turn arbitrary malformed input into an accepted program, prove headers,
or discharge code encodings and ideal service contracts by assuming a replay conclusion.

Actual example evidence:

- `ScopedSequenceCorrect` compiles the saved CCZPort source and derives complete sequence
  replay and emitted decoding for arbitrary environments and relocation offsets. The original
  saved OCaml target is independently replay-certified, and its resulting cursor equals the
  generated cursor at zero offset. It is not claimed to be the same literal internal tree:
  the two representations retain different index expressions and allocation-origin metadata.
- `ScopedOverwriteCorrect` compiles the saved parametric LocalSequence source through the same
  entry point. Its proofs quantify over all environments and offsets and cover partial CCZ
  replacement by Y preparation, both c/m record namespaces, the final c[0] overwrite and
  conditional frames. The latest c[0] and m[0] pairs are derived explicitly.

Validation: the integration build passed (3905 jobs), and all 35 new proof gates accepted
only standard Lean axioms. The surgery suite passed 33 Choi-channel cases plus encoded-Y,
CCZ, descriptor, width, rotation, scope/refusal and mutation controls. Fresh exports reproduced
28 original ASTs and 34 mutations with 10 parser/R1/export refusal controls. AllFixtures and
LocalSequenceFixture hashes match their regenerated output. The corpus regenerated 31 inputs:
26 positive artifacts are identical and five negative controls remain unchanged. The new
examples are registered in FormalRV.lean and scripts/ReviewQecExamples.ps1. Logs and proof/hash
summaries are in compiler/_scratch/m5-scoped-replay-*.

M5 remains open under its original whole-file criterion. The next integration target is the
retained recursive dispatcher: use the new record-aware receipt at its local leaves/sequences,
propagate these joint invariants through guards, branches, loop return summaries and gadget
calls, and construct symbolic family selectors. Then connect those generated derivations and
resource bounds to the uniform whole-file quantum endpoint. M6-M8 remain unchanged.

### M5 progress: nested runtime guards on the common scoped path, 2026-09-10

`ScopedControlLowering.lower` now recursively compiles sequences and retained runtime guards
using the record-aware local compiler. Every guard selector is obtained from the generated
producer-origin record context. Its dependent receipt determines the returned state, exact
instructions, target tree, syntax budget and all possible branch cursors. Conditional frames
retain their specialized local rule. This path does not unroll or erase runtime guards.

`RecordFamilyGuards` proves weakening for scalar records and retained loop families, including
arbitrary outcomes and empty skipped histories. `ScopedGuardReturn` preserves origin tags,
commutes weakening with relocation, and weakens only the body's new export prefixes. Its taken
and skipped laws retain different active mappings while sharing the final reservation cursor;
logical allocation ledgers remain valid. These operations preserve imported ports and records.

`ScopedControlContext` derives reservation totals, resource windows, active-port/record contexts
and resource floors for every output branch by induction on accepted recursive lowering.
`ScopedControlCorrect.Lowered.replay` uses these generated conclusions to construct source
replay; no intermediate branch histories or replay derivations are supplied. Its `decoding`
and `expands` construct decoding of the same receipt's exact relocated syntax, with stability
for any sufficient budget and call fuel. This extends the previous local-sequence result
through arbitrarily nested supported runtime guards. Initial invariants and local code/axis/
band conditions retain their documented contracts.

Actual example evidence:

- The new `NestedRuntimeGuards.qppm` goes through the real OCaml parser/compiler/exporter.
  It partially overwrites a CCZ resource inside two nested guards, then uses an untouched
  port and performs a new post-guard preparation/measurement. `ScopedNestedGuards` derives
  source replay, emitted decoding and final contexts for every parameter environment and
  relocation offset. All three output cursors reserve six slots. The exported OCaml target
  independently replay-certifies at the default environment and yields the same three cursors.
- `ScopedGuardedArtifacts` runs the saved GuardedPreparation and GuardedOverwrite artifacts
  through this same recursive path, uniformly over environments/offsets. The overwrite proof
  identifies the new Y block on the taken branch and the original T block on the skipped
  branch; both reserve two slots.
- Lean rejects post-guard reads from the uncertain ancilla[i+1] port and c[2] record. The new
  `scoped_runtime_guards` OCaml regression, registered in Dune's runtest alias, confirms those
  same refusals and the exact retained allocation-depth trace: [0,3), [3,4), [4,5), [5,6),
  respectively at nesting depths 0, 1, 2 and 0.

Validation: the full OCaml test suite passed ("dune runtest --force"), including the new
runtime-guard regression. The integration build passed (3914 jobs) with all 51 new proof gates using only
standard Lean axioms. Fresh nested-guard Lean/QEC exports match their saved hashes. The artifact
check passed all seven saved source/target pairs and their actual AST export. The corpus
regenerated 31 inputs: 26 positive artifacts are identical and five negative controls remain
unchanged. New handwritten proofs passed width, BOM and proof-escape audits. The new fixture's
fresh export, hash checks and proof modules are registered in scripts/ReviewQecExamples.ps1;
its example modules are registered in FormalRV.lean. Logs are in compiler/_scratch/m5-scoped-guards-*.

M5 remains open under its original criterion. Next, this common scoped path must incorporate
embeddings and parameter choices, general retained loops and gadget calls, and symbolic
record-family selector construction; then the generated resource/context/replay/syntax
conclusions must feed the uniform whole-file quantum endpoint. Guard bodies containing those
not-yet-integrated forms remain refused here. Existing older interfaces remain for their
consumers. M1-M4 and the remaining M6-M8 contracts are unchanged.

### M5 progress: scoped embeddings and canonical sparse replay, 2026-09-10

`ScopedControlLowering.lower` now recursively accepts embeddings, including embeddings inside
runtime guards and guards inside embeddings. The indexed lowering receipt records the embedded
configuration. `ScopedEmbeddingContext` proves entry and caller restoration for active ports,
record origins, reservations and resource floors. The common context, resource, replay and exact
syntax inductions now cover this constructor. Caller placement is recovered from a real input
cursor, with empty executions proved separately; there is no new nonemptiness premise on the
existing dense replay interface.

`ScopedEmbeddedCorrect` checks the actual exported `EmbeddedScope` source for every environment
and relocation offset. Its explicit measurement-placement theorem yields data `off + 1` inside
the nested embeddings, data zero in the continuation, and the relocated prepared ancilla.
Both runtime outcomes retain that first preparation. Emitted syntax expands to the constructed
tree for any sufficient budget and any fuel. The actual OCaml embedding regression also passes;
fresh export SHA256 is `8C80B95EBBD579F5C38BD7E82CFA260FFA32807AE2241014DBB1F5AB16C8FA84`,
identical to the saved fixture.

The next parameter-choice connection needs sparse allocation: both arms reserve disjoint static
bands, while only the selected arm executes. `ScopedSparseReplay` now connects the scoped path
to the existing canonical sparse producer without altering the dense interface. Its `correct`
theorem derives sparse replay, returned port/record contexts and resource floors from accepted
lowering. Its `producer_after` identifies the independent producer's exact returned cursors;
`certifies` packages that acceptance and the returned invariants with sufficient-budget decoding
of the same receipt's relocated syntax. Initial context/allocation invariants, a nonempty input
list, and local code/axis/band conditions remain explicit. No quantum axiom or syntactic padding
instruction was added.

`ScopedSparseEmbedded` applies this result uniformly to the actual embedding source with any
unused logical prefix. Its five-slot example is independently certified: both guard outcomes
reserve through seven, ancilla zero remains at slot five on both, and ancilla one exists at slot
six only on the taken outcome. The original dense checker refuses the same nonconsecutive
allocation, confirming that the sparse test exercises an actual gap. This is a relocated
reference output, not a claim that the saved OCaml file already has this artificial prefix.

Validation: the integration builds passed (3917 and 3919 jobs), covering all 46 proof gates in
the affected common modules and new examples; 29 gates are new in this checkpoint. All use only
standard Lean axioms. The full OCaml `dune runtest --force` suite passed. Fresh corpus checking
compiled 31 inputs: all 26 positive artifacts are identical, and five negative controls remain
unchanged. All seven source/target artifact pairs and their actual AST export passed checking.
The two new example modules are registered in `FormalRV.lean` and `ReviewQecExamples.ps1`.
The touched handwritten Lean files passed width, BOM and proof-escape scans; the review script
parses successfully. Logs are in `compiler/_scratch/m5-scoped-embedding-*` and
`compiler/_scratch/m5-scoped-sparse-integration.log`. This is a targeted integration build, not a
claim of a clean full-repository build or complete compiler correctness.

M5 remains open. The scoped sparse connection is now available for parameter-choice arm entry
and return; the choice dispatch/join and synthetic loop-binder transport still need integration.
General retained loops, gadget calls, symbolic record-family selectors and the uniform
whole-file quantum endpoint remain open. M1-M4 and the M6-M8 contracts are unchanged.

### M5 progress: scoped parameter-choice arms and retained syntax, 2026-09-10

`ScopedChoiceContext` now constructs origin-aware arm entry and return. The second arm retains
the incoming active bindings while starting after the first arm's static resource bands and
keeping its allocation ledger. The join retains both new export prefixes, weakens their
uncertain writes, and restores the incoming suffix. Theorems derive both selected-arm contexts,
including parametric record families, from actual histories plus empty histories for the
unselected arm. Allocation coverage/separation and resource floors remain valid.

`ScopedChoiceLowering.lower` constructs both arm receipts from the scoped compiler.
`Result.correct` generates canonical sparse source replay and returned port/record/resource
invariants. `lowerThen` also compiles the continuation against that generated join;
`ThenResult.correct` composes its replay without caller-supplied intermediate histories or
summaries. Allocation and imported-origin preservation are derived from those same receipts.
These arm/continuation bodies currently support the forms accepted by `ScopedControlLowering`,
including nested runtime guards and embeddings, but not recursively nested parameter choices.

`ScopedEnvironment` extends extensional environment transport to scoped origins, allocation
ledgers, parametric record families and local measurement/rotation conditions. This supplies
the synthetic-binder connection. `ScopedChoiceSyntax` emits two complementary retained loops,
derives their exact relocated decoding, constructs source replay in the selected arm's actual
binder-extended environment, and restores the outer context before the continuation.
`correct_then` combines retained choice syntax and continuation replay; `then_expands` gives
decoding stability for every sufficient budget and any call fuel. The indexed predicate rule
derives a bound of exactly zero or one. Administrative-name freshness and the existing initial
context/allocation/code/axis/band conditions remain explicit; no decoded syntax or intermediate
history is a theorem input.

`ScopedParameterGap` uses the complete actual exported `ParameterGap.qppm` source. Its selected
replay is proved for every environment and relocation offset. Its retained replay is proved
under administrative-name freshness, discharged by `every_parameter` for every natural `n`
and every relocation offset. At `n = 0` and `n = 1`, the selected preparation occupies slots
zero and one respectively; the common continuation allocates slot two and reserves through
three. Retained decoding yields the same checked cursors at both controls. Cross-arm reads
and uncertain returned-port reads are refused in Lean and by the actual OCaml exporter.

Validation: the integration build passed (4057 jobs), including all 47 new proof gates and
the existing actual-file `ParameterGap` quantum controls. All new gates use only standard Lean
axioms. Full `dune runtest --force` passed. Fresh corpus checking compiled 31 inputs: 26 positive
artifacts were identical, and five negative controls remained unchanged. The fresh ParameterGap
Lean export hash is `04912DF9B0DF55C23CF819D8AA33CF113CEB4A9779F5052F2232A37F4EF71CEF`;
its QEC hash is `FD8CD1A63511BBB276F5CFECFDB2B3C80AF926E069525D0099712513F9D36EC7`.
Both equal the saved artifacts. The new example is registered in `FormalRV.lean` and the review
script; new handwritten modules pass width, BOM/proof-escape checks and the script parses.
Logs and explicit OCaml refusal controls are in `compiler/_scratch/m5-scoped-choice-*`.

M5 remains open under its original criterion. Scoped arm joins and synthetic-binder transport
are now proved; the next step is recursive choice dispatch using these constructions. General
retained loops, gadget calls, symbolic record-family selectors and the uniform whole-file
quantum endpoint remain open. This checkpoint does not claim literal OCaml implementation
refinement or completion of M6-M8. Existing contracts and consumers are preserved.

### M5 progress: recursive scoped choices, guards and embeddings, 2026-09-10

`ScopedRecursiveLowering.lower` now recursively composes the scoped compiler through sequences,
parameter choices, runtime guards and embeddings. Both parameter arms receive the entry bindings
and consecutive reservation bands; generated loop names advance through both arms. The lowering
receipt derives origin-tagged port/record prefixes, allocation coverage/separation, imported
reservation preservation, resource-cursor growth and environment transport of local conditions.
General source loops and gadget calls remain outside this walk's accepted forms.

`ScopedRecursiveSyntax` constructs exact relocated decoding of this same receipt, including
nested complementary loops and guards, with stability for every sufficient budget and any fuel.
`ScopedSparseGuard` proves taken/skipped return contexts when runtime guards enclose allocation
gaps: skipped outcomes retain the entry's active bindings and advance only to the decoded
preparation ceiling. The static allocation boundary remains a separate bound.

`ScopedRecursiveCorrect.Lowered.correct` performs the full recursive induction for these forms.
It derives canonical sparse replay and every output's scoped port/record context and resource
floors, including choices inside guards and embeddings around nested choices. Choice bodies use
their actual administrative binder environments and restore the caller environment afterward.
No intermediate history, branch summary or replay derivation is supplied.
`Lowered.certifies` identifies the independent producer's actual output cursors, attaches the
generated invariants, and provides decoding of the emitted syntax at every sufficient budget.
Initial scope/allocation/resource invariants, a nonempty cursor list, fresh administrative names
and the existing code/axis/band conditions retain their explicit contracts.

`ScopedRecursiveChoices` uses the complete actual NestedChoice, GuardNestedChoice and
NestedEmbedding source artifacts. All three replay-certify for every natural parameter,
relocation offset and fuel. Their generated syntax decodes uniformly at sufficient budgets.
At parameters zero, one and two, independent replay of the actual saved OCaml target yields
the same complete cursors as the recursive reference output. All branches reserve through slot
seven, and the continuation preparation binds slot six. The enclosing runtime guard has a third
cursor for its skipped branch. Uncertain ancilla[1] and c[1] reads remain refused after every join.

The new `scoped_recursive_choices` OCaml regression, registered in Dune's runtest alias, reads
those same three sources. It checks four retained choice loops, exact logical bands [0,3),
[3,4), [4,5), [5,6), [6,7), and both uncertain-read refusals in each artifact. Fresh exports of
all three Lean/QEC pairs match the saved files. The example is registered in `FormalRV.lean`
and the repeatable review script.

Validation: the integration build passed (4075 jobs), including all 30 new proof gates and
the existing guarded/embedded actual-file controls. All new gates use only standard Lean axioms.
The full OCaml suite passed after retrying a Dune RPC startup failure that occurred before tests
ran. Corpus regeneration compiled 31 inputs: all 26 positive artifacts were identical and five
negative controls remained unchanged. Handwritten modules pass width, BOM and proof-escape
audits; the review script parses. Logs are in `compiler/_scratch/m5-scoped-recursive-*`, with
the successful full-suite log named `m5-scoped-recursive-runtest-retry.log`.

This closes the recursive scoped choice/guard/embedding connection. M5 remains open for general
retained loops, gadget calls, symbolic record-family selectors and the uniform whole-file quantum
endpoint. M1-M4 and the remaining M6-M8 contracts are unchanged. No full compiler correctness or
literal OCaml implementation refinement is claimed by this checkpoint.

### M5 progress: symbolic affine-family selectors and scoped relocation, 2026-09-10

`SymbolicSelectorRange` checks natural-valued bound containment using normalized expressions and
constant offsets. It supports lexical reader binders and directly bounded candidate indices.
Its theorem proves both inequalities for every environment satisfying the reader scope; a
possibly empty producer cannot be treated as having executed a writer outside that scope.

`SymbolicFamilySelector.produce` constructs a selector receipt for a retained loop with one
certain affine writer. It searches the arithmetic inverse and the reader's lexical binders,
checks re-substitution, proves positive stride and range membership, and emits the producer's
base plus iteration pitch plus body band. `Receipt.latest` and `Receipt.lookup` prove the chosen
record against actual iteration-ordered histories, for all parameter/table environments and
all allowed outcomes. The caller supplies no candidate, inversion proof or concrete history.
The semantic theorem quantifies over any history represented by the family contract.

`resolve` composes these receipts with scalar entries in the existing origin-tagged record
context. A known-empty family falls through even if its body is nonlinear or guarded. A failed
nonempty/unknown family and an uncertain newest scalar stop lookup; they cannot expose an older
record. Multiple writer rows are conservatively refused by this new symbolic producer.

`Read.placed_lookup` proves selection after the existing depth-sensitive context relocation.
Its proof shifts each actual producer history according to that producer's origin. It does not
assume that moving a family base and rebuilding its selector yields syntactically identical
associated additions. Imported records stay fixed while deeper local producers move. This is
the semantic interface needed to replace scalar-only lookup in the scoped loop integration.
The old scalar-only lookup and its stronger syntactic commutation theorem remain intact.

`SymbolicFamilySelectors` extracts the actual `AffineLoopRecords` source indices and loop bounds.
Accepted scoped body lowering supplies the normalized writer entry and record pitch, checked
against the family summary. The generated selector equals the actual OCaml emitted band for
every environment. Lookup is proved for every admissible reader iteration, arbitrary prior
records, and origin-sensitive relocation; zero reader iterations are handled explicitly.
Controls cover guarded scalar/family writers, wrong parity, excessive reader ranges, multiple
writer rows, known-empty nonlinear families, and unknown newer families. The example is
registered in the root imports and repeatable review script.

Validation: 37 new proof gates pass with only standard Lean axioms. The full OCaml suite passes;
the expanded affine-loop regression checks exact strided/empty-loop selectors and five refusals.
Fresh export of the actual affine-loop Lean/QEC pair is byte-identical to the saved pair. Corpus
regeneration compiles 31 inputs, preserving all 26 positive artifacts and all five negative
controls. Logs are `compiler/_scratch/m5-family-selector-*`. The initial direct Dune invocation
could not find OCaml; the checked runs use the configured switch via `opam exec -- dune`.

M5 remains open: the common recursive dispatcher must generate lexical reader scopes, loop
body/return contexts and call interfaces, integrate multiple-writer families safely, and reach
the uniform whole-file quantum endpoint. This checkpoint closes single-affine-writer symbolic
selection and its mixed-context relocation proof, not general loop lowering or OCaml refinement.
M1-M4 and M6-M8 retain their recorded contracts.

### M5 progress: multiple-writer order and shared scoped lookup, 2026-09-10

`LoopLatestWriter` proves selection in actual iteration-before-body history order. Older writes
to the same key are permitted: later iterations win first, then newer body positions within an
iteration. No transposition of overlapping rows or global write-key uniqueness is assumed.

`SymbolicFamilyOrder.produce` searches the generated writer entries for a candidate whose
iteration and body position provably dominate every possible competitor. Every candidate uses
the existing checked affine inversion and reader-range containment. Competing source registers
are skipped; checked affine interval separation also permits skipping guarded disjoint writers.
For overlapping writers, all earlier-priority body positions must select a strictly earlier
iteration, while later-priority positions may tie. A candidate is accepted only after these
checks cover every row. `Receipt.latest` and `Receipt.lookup` establish the resulting record for
all admissible environments, arbitrary tables and every allowed outcome history.

The mixed `SymbolicFamilySelector.resolve` now tries this producer after the single-writer path,
and its existing `Read.placed_lookup` proves the result under origin-sensitive relocation.
The original public declaration names and theorem signatures are preserved. The single-writer
construction has moved into `SymbolicFamilyWriter.lean` to keep dependencies acyclic; the mixed
resolver imports both producers. The range checker now also proves a literal lower bound from
an arbitrary natural-valued expression plus a sufficient constant offset.

`OrderedFamilySelectors` obtains both writer entries and pitch from accepted scoped lowering
of the actual same-iteration and historical crossed-iteration sources. The first selects [6,8);
the crossed example selects [4,6), disagrees with the frozen incorrect [2,4), and agrees with the
independently validated repaired target. The crossed reference result holds for every loop count
n+2 as well. This does not change the production OCaml compiler's existing conservative refusal
of the crossed escaping-read case.

The new actual `MultipleWriterRecords.qppm` has two writes per iteration followed by a parametric
consumer loop. Its source body agrees with the accepted body lowering; the generated selector
equals the fresh OCaml target band [4*j+2,4*j+4) for every environment. Lookup is proved for every
admissible reader iteration. Independent complete-file replay certification additionally checks
n=0,1,2,3. Controls retain refusal of possibly conflicting guarded writers and selection from an
empty family, while a guarded writer in a provably disjoint range can be skipped. The earlier
mixed resolver still handles known-empty families by falling through safely.

Validation: 32 new proof gates pass with standard axioms only, and the integration build passes
(4087 jobs), including the earlier single-writer and recursive scoped examples. The full OCaml
suite passes, including the new fixture export. Fresh exports of the multiple-writer Lean/QEC
pair and the same-iteration fixture are byte-identical to the saved artifacts. The new fixture
and proof example are registered in Dune, root imports and the review/regeneration script.
Logs are `compiler/_scratch/m5-family-order-*`.

M5 remains open for general loop/call dispatch, automatic lexical scope and returned-context
construction, selector admission coverage, and the uniform whole-file quantum endpoint. A
parameter-dependent winning writer that the checker cannot establish still causes refusal;
this checkpoint does not claim completeness for every mathematically resolvable family.
M1-M4 and M6-M8 retain their recorded contracts.

### M5 progress: scoped family consumers and constructed loop reentry, 2026-09-10

`ScopedFamilyConditional.lower` uses the checked mixed-family resolver to generate an
origin-tagged selector and lowered operands. Its receipt supplies source matching and exact
relocated target decoding. `ScopedSequenceRecords.lowerWithScope` threads these receipts through
sequences; `ScopedRecursiveLowering.lowerWithScope` also handles family-backed runtime guards,
choices and embeddings. The existing recursive correctness induction now derives both guard
branch contexts and their resource floors for these readers. Existing public scalar APIs and
proof signatures remain intact.

`ScopedLoopScope.enter` constructs lexical reader bounds from the retained loop's bounds.
Rebinding drops old constraints whose names or bounds depend on the newly bound variable.
Accepted bounds are independent of their own binder; self-dependent bounds are conservatively
refused because their enclosing values cannot be reused as body expressions after shadowing.
`Receipt.holds` derives the body scope for every actual trip, and the empty-range result prevents
inventing an iteration. The actual multiple-writer reader uses this generated scope.

`RecordFamilyBinderContext.tracks` transports mixed scalar/family record histories under checked
binder independence. The proof preserves complete executed histories, including overlapping
writers and arbitrary guard outcomes. A family's own binder shadows an outer binding in its
body, while its bounds, pitch and base must remain independent. `ScopedLoopBinderContext.transfer`
combines this with active-port transport, sparse allocation boundaries and all resource floors.

`ScopedLoopIterations.histories` constructs the actual cursor sequence from an accepted common
recursive body and a single initial invariant. It handles arbitrary trip counts and branching
runtime guards when the body's returned ports and record exports agree with its imports.
Allocation/import conditions, binder hygiene and arithmetic room remain explicit. This path
currently handles export-preserving bodies; it does not silently assume that a body which writes
or prepares preserves its imported context. Those bodies still require effect-based return and
reentry construction. `ScopedLoopSyntax` derives retained target decoding and composes these
iteration derivations into source-loop replay, evaluating bounds before installing the binder.

`ScopedFamilyConsumers` checks the actual multiple-writer conditional body plus a family-backed
runtime guard around an embedded two-frame body. It proves generated-scope selection, returned
records/resources, exact emitted decoding and independent replay acceptance. Controls refuse a
missing reader scope, conflicting guarded writers, and the old scalar-only route.
`FamilyBinderReentry.consumer_loop` now proves independent replay acceptance for the complete
consumer loop extracted from `MultipleWriterRecordsFixture.source`, for every parameter/table
environment and trip count satisfying its initial context and ordinary name conditions.
Intermediate cursor lists, per-iteration record contexts, allocation/import facts, reader scopes,
resource ordering and iteration-name freshness are derived. `actual_loop_decoding` decodes the
loop extracted from the saved OCaml target to exactly the same action tree, using the uniform
actual-band theorem. The initial producer family/context is still supplied; this is not yet a
whole-file quantum theorem for both producer and consumer loops together. Additional controls
check shadowed binders, removal of invalid outer constraints and refusal of changing free bounds.

Validation: all 52 new proof gates pass with only standard Lean axioms. The final integration
build passes (4109 jobs), including both new examples and the earlier recursive examples. The
full OCaml suite passes. A fresh multiple-writer Lean/QEC export is byte-identical to the saved
pair; corpus regeneration preserves all 26 positive artifacts and five negative controls, and
all seven source/target artifact pairs and their AST export pass comparison. Handwritten line
width, proof-escape, BOM and review-script parsing checks pass. Logs are
`compiler/_scratch/m5-family-consumer-*`. No OCaml implementation change was needed here.

M5 remains open: connect the new retained-loop path to the common recursive dispatcher; generate
return/reentry contexts for writing/preparing and nested loop bodies; integrate gadget calls and
their ABI; finish remaining admitted-selector coverage and the uniform whole-file quantum
endpoint. M6-M8 still cover the raw-file/CLI connection, full coverage/cleanup, and literal OCaml
implementation refinement under their recorded contracts. None is marked complete by this
checkpoint's example, replay or proof-gate counts. No files were staged, committed or pushed.

### M5 progress: effect-based scoped reentry for writing/preparing loops, 2026-09-10

`EffectRecordFamilies.reenter` extends source-effect masking to mixed scalar and retained-family
records. Affected rows become uncertain; other registers retain their latest writer. The proof
filters actual executed histories, including overlapping rows and arbitrary guard outcomes,
and reconnects them to the actual returned record store. It does not assume that the complete
record store is unchanged when only one namespace is preserved. Repeated masking is idempotent.

`ScopedEffectLoopEntry` retains producer origins, next positions and individual allocation
reservations while replacing possibly overwritten imports with safe barriers. Masking commutes
with origin-sensitive relocation. Its restoration theorem derives scoped cursor invariants and
all resource floors from incoming/exiting contexts and source effects. Allocation coverage is
preserved for surviving imported ports, while invalidated ports do not manufacture live bindings.
The dependent record-erasure equation remains part of the state and is preserved by construction.

`ScopedLoopBodyReentry.lower` now masks imports using inferred source effects before invoking
the common recursive scoped compiler. `correct` derives replay, every returned branch's safe
reentry context, allocation coverage and import separation from the accepted body receipt.
Effect preservation comes from `SparseSourceEffects.inferred`; no independent preservation
witness or returned history is supplied. `ScopedEffectLoopIterations.histories` composes this
with binder transport and arithmetic room to construct all iteration cursors. It supports bodies
that write records and prepare ancillas, including runtime guards. The earlier export-preserving
iteration API is unchanged.

`ScopedEffectReentry` lowers the actual body of `checked_guarded_loop.qppm`: prepare T,
measure the prepared ancilla into c[i], and conditionally overwrite it with a Y preparation.
The generated reentry retains both logical reservations on every branch and restores the safe
imports. The first two actual writes from `MixedLoopRecords.qppm` provide the mixed-register
control: after masking the c-writing body, c[3] is refused and m[0] remains selectable. Local
measurement conditions, preparation counts and allocation facts are discharged in Lean.

`ScopedEffectIterations` lowers that actual guarded body once at symbolic iteration positions.
Its generated bounds are proved to advance by three physical ancillas, two records and two
logical slots per iteration. `loop_certified` derives independent sparse replay acceptance for
the actual source loop at every parameter/table environment and trip count, including zero,
from the initial cursor/resource invariant and ordinary name freshness. Allocation/import
conditions, iteration-name freshness, local measurement conditions, effect preservation and
all intermediate cursors are constructed. The emitted reference loop is decoded by the common
`ScopedLoopSyntax` theorem. The existing separately constructed whole-file quantum theorem for
the saved OCaml guarded-loop artifact remains an integration regression; this checkpoint does
not claim a new literal equality between the two protocol ASTs.

The remaining M5 obligations are now more specific. The common dispatcher still must install
loop scopes and resource pitches, call the new iteration path, and construct escaping record
families/port summaries from exact scoped body histories. Reentry deliberately discards new
body exports from the next iteration's imports; exporting those writes after the loop is a
separate unfinished obligation. Nested loops, the production zero/single-trip special case,
gadget parameter/placement/return interfaces, remaining selector admission coverage and the
uniform whole-file endpoint also remain open. M1-M4 and M6-M8 retain their recorded contracts.
No milestone is marked complete merely because these examples or proof gates pass.

Validation for this checkpoint: all 44 new proof gates pass with standard axioms only, and the
final integration build passes (4122 jobs), including the existing guarded-loop whole-file
quantum proof and the earlier family-consumer proofs. OCaml source-effect regressions pass.
Fresh guarded-composition and mixed-loop exports are byte-identical to the saved artifacts.
The corpus check compiles 31 inputs, preserves all 26 positive artifacts and five negative
controls, and all seven source/target artifact pairs plus their AST export pass comparison.
Handwritten width/BOM/proof-escape checks and review-script parsing pass. Logs are
`compiler/_scratch/m5-effect-reentry-*`. Both new examples are registered in root imports and
the repeatable review script. No OCaml implementation change, staging, commit or push occurred.

### M5 progress: exact scoped record histories and generated loop-family returns, 2026-09-10

The common recursive correctness induction now constructs exact record-store extensions.
`ScopedRecordHistory.Delta` fixes the incoming store and records only the newly added,
origin-tagged export prefix, with the actual writes represented by each row. This is stronger
than an absolute lookup-tracking invariant: neither the incoming store nor its used-record log
can be replaced by an existential initial history. Sequences concatenate newest-first histories;
embedded bodies preserve them; taken guards weaken certainty without deleting writes; skipped
guards retain barriers but contribute empty writes. Choice joins include only the selected
arm's writes, preserve the other arm's barriers, and transport every row through the selected
environment. `ScopedSparseRecordHistory` carries these facts through reservation-only sparse
refinement.

`ScopedRecursiveLowering.Lowered.correct_records` derives these histories for all common
constructors, including family-backed guards. `certifies_records` attaches them to the exact
independent producer certificate and emitted reference syntax. `records_of_replay` uses producer
determinism to transfer them to an already-constructed replay. The existing `Lowered.correct`
statement and downstream interface are unchanged; its proof now delegates to the stronger
induction instead of maintaining a duplicate recursive proof.

`ScopedScalarHistory` proves that the common compiler's new record prefix consists of scalar
measurement rows at its producer depth. Its executable row extraction is proved lossless for
accepted lowering. Exact histories yield each row's actual outcome, preserving duplicate
writes and optional guarded writes after relocation. `ScopedEffectLoopIterations.record_histories`
reuses the existing reentry induction and attaches exact histories to every iteration.
`ScopedLoopRecordReturn` reconstructs a predecessor path for every final branch and derives the
retained family in iteration-before-site order. `record_exports` combines these results: one
accepted common body yields all iteration cursors, replays, exact histories and its escaping
record family, including zero trips. No intermediate history, family-row shape or outcome
witness is supplied by the caller. Ordinary initial-context, resource-room, lexical/name and
local-instruction conditions remain explicit as in the previous iteration theorem.

Reusable family semantics were separated into `LoopRecordFamilyHistory`; the outcome accessor
moved to `LoopRecordOutcomes`. Existing declarations, signatures and docstrings are preserved,
and the old body-specific modules re-export their dependencies. This removes the old recursive
compiler dependency from the shared family proof without copying its mathematical development.
An unrelated arithmetic dependency failed during the initial import build; it was not treated
as evidence against the new theorem or silently edited.

M5 remains open. This checkpoint constructs escaping record families, but not the complete
origin-tagged loop-return state: port summaries, caller-depth reservation-ledger summarization
and their connection to the common loop dispatcher remain. The dispatcher still must synthesize
scopes/pitches and handle nested loops, the production zero/single-trip admission special case,
and gadget interfaces. Remaining selector admission coverage and the uniform whole-file quantum
endpoint are also open. M1-M4 and M6-M8 retain their recorded contracts.

`ScopedLoopRecordExports.loop_record_export` checks the actual parsed guarded-loop source for
every parameter environment and trip count satisfying the initial cursor/resource contract.
The independent certificate's actual output records track the family generated by the common
body compiler. Initial allocation/import facts, local conditions, intermediate cursors and
row outcomes are discharged or derived. `reader_sound` proves later scoped reads against this
newly generated family; the concrete n=3, j=1 row is exactly band (2,4). A negative control
refuses a reader scope whose upper bound is n+1. This is a returned-family/replay theorem for
the reference lowering of the actual source; it does not assert new literal equality with the
saved OCaml target AST or by itself supply the final whole-file quantum theorem. The saved
artifact is separately regenerated and the earlier guarded-loop quantum proof is an integration
regression. The example is registered in root imports and the repeatable review script.

The composed `ScopedLoopRecordExports.loop_reader` endpoint derives the final c[j] lookup on
every independently certified output directly from accepted source-loop lowering and the
initial cursor/resource contract. It does not take returned family tracking as an input.

Validation: 46 new proof gates pass with standard Lean axioms only; the 11 shared family gates
also pass in their new module. The integration build passes (4135 jobs), including the old
body-specific family API, the actual family consumer, and the saved guarded-loop whole-file
quantum proof. Corpus regeneration compiles 31 inputs, preserves all 26 positive artifacts and
five negative controls, and all seven source/target artifact pairs plus their AST export pass.
The freshly generated GuardCompositionFixtures.lean is byte-identical to the saved artifact
(SHA-256 00dd0f87ca5e659fa054d4e8908d534f7b06e02eb08f44242da17423b54bd7d3).
Source-effect regressions pass. Logs are `compiler/_scratch/m5-scoped-record-return-*`.
No OCaml implementation edits, staging, commit or push were performed by this checkpoint.


### M5 progress: exact port histories, finite loop summaries and family origins, 2026-09-10

`ScopedRecursiveLowering.Lowered.correct_histories` now derives both exact record-store and
active-port extensions from accepted common lowering. The induction covers every constructor
of the current scoped walk, including parameter choices and guarded preparations. A skipped
preparation retains its syntactic barrier and allocation reservation while contributing no
active-port writes. The histories are attached to the canonical independent replay producer
and exact emitted reference syntax. Existing record-only public statements delegate to the
joint proof; their contracts are unchanged.

`PortBarrierHistory` compresses arbitrarily many actual port updates into one fixed marker
list. Writes are partitioned by the first applicable source-slot barrier, preserving the
complete active map, not just one successful lookup. `ScopedLoopPortReturn.returned` uses the
compiler-derived histories to prove the production barrier policy for arbitrary trip counts.
Constant source slots remain specific barriers, and symbolic slots conservatively block all
potentially affected imports. Statically empty loops preserve the caller ports. The generic
barrier lemmas moved unchanged into `LoopPortBarriers`; the older `LoopPortReturn` re-exports
them, removing an unnecessary body-compiler dependency without duplicating the proofs.

`ScopedEffectLoopIterations.context_exports` combines independent replay, exact histories,
the escaping record family and the finite port summary for every final branch. No intermediate
cursor, port history, row outcome or returned tracking witness is supplied independently.
Initial context invariants, local instruction conditions, per-iteration resource room and
lexical/name conditions retain their explicit contracts.

`ScopedLoopReservation` retains the entire logical allocation envelope at the caller depth.
Its proofs establish coverage of every slot in every iteration, separation from imported
reservations, and safe entry into a sibling body at the next depth. It preserves the record
field for the separately proved family-return phase. Deriving the pitch from the common
loop dispatcher and joining this allocation state to the complete semantic state remain open.

The record-origin return now distinguishes two relocation cases. If the caller moves, store
unplaced body rows and move the family base. If the caller does not move, retain the already
placed body rows. `RecordFamilyRebase` proves equality of all writes and represented histories
when the moved offset is independent of the retained loop binder. `ScopedLoopFamilyOrigins`
constructs the dependent record context and derives its tracking from accepted body lowering.
The original scalar rows, duplicates and skipped outcomes are preserved, and the offset is
applied exactly once. This removes the family-origin rebasing obligation identified during the
joint-return review; it does not yet assemble all fields of the final scoped compiler state.

`ScopedLoopContextExports` uses the actual parsed GuardComposition loop and its accepted common
body lowering. The uniform example derives both output contexts from independent certification.
It checks stale anc[0] refusal, continued access to caller anc[1], unchanged caller patch origin,
static-empty preservation, two reserved logical slots per trip, complete interval coverage and
sibling reentry. For the same generated record family, both origin cases read c[1] at band
(102,104) after relocation by 100. A kernel-checked negative example shows that moving a
binder-dependent offset from body bands to family base changes the writes. This establishes
why the free-offset premise is needed; it is not a claim of a production compiler bug.
The example is registered in the root imports and repeatable review script.

Remaining M5 work: assemble the complete returned scoped state and its resource/lexical
invariants; derive admission scopes, resource pitches and joins in the common loop/call
dispatcher, including nested loops, zero/single-trip admission and gadget interfaces; close the
remaining selector coverage and uniform whole-file quantum endpoint. The common recursive
walk still has no general source-loop or gadget-call constructor. M1-M4 remain complete under
their recorded contracts; M6-M8 retain raw-file/CLI certification, finite coverage/cleanup and
literal OCaml implementation refinement. This checkpoint does not claim M5 or whole-compiler
correctness is complete.

Validation: the 77 new proof gates and four relocated shared gates pass using standard Lean
axioms only. The guarded-loop example has 14 checked obligations. The initial integration build
passes (4148 jobs), including the prior family consumer, saved guarded-loop quantum proof and
older loop return APIs. Final integration with the family-rebasing proofs passes (4150 jobs).
All 16 touched Lean files pass the width/BOM/proof-escape audit; the review script parses and
the tracked diff passes whitespace checks. Corpus checks compile 31 inputs: all 26 positive artifacts are identical,
and five negative controls remain unchanged. All seven source/target artifact pairs plus the
actual AST export pass. The regenerated GuardCompositionFixtures.lean is byte-identical
(SHA-256 00dd0f87ca5e659fa054d4e8908d534f7b06e02eb08f44242da17423b54bd7d3).
Logs are compiler/_scratch/m5-scoped-port-return-*. No OCaml source edits, staging, commit or
push were performed by this checkpoint.


### M5 progress: assembled scoped loop exit state, 2026-09-10

`ScopedLoopExitState.close` now constructs one dependent scoped state containing the returned
port summary, origin-tagged record family, caller-depth logical reservation envelope and all
terminal resource positions. Its record erasure equation is part of the constructed value.
The compiler's post-body serial is retained. The executable `layout` check ties the body's
logical entry expression to caller.next + (i - lower) * pitch through certified folding and
checks that the lower bound, caller base and pitch are free of the loop binder. `offsetFree`
checks the same independence for all four outer resource offsets.

`logical` and `positions` prove the complete endpoint equations, including zero/reversed ranges:
the terminal substitution is lower + (upper - lower). `leave` restores the caller's scalar
context, placement, active ports, record family, reservation bound and all resource floors.
`allocated` proves the assembled state's allocation invariant, rather than only the separate
reservation phase. These are semantic return proofs; layout/pitch synthesis still belongs to
the common dispatcher.

`ScopedEffectLoopIterations.exit_correct` composes the return with the accepted body, exact
iteration histories and retained source loop. It derives source replay and the complete
returned sparse/resource/allocation invariants. The caller supplies initial invariants and
the existing local/resource/admission conditions; no final port history, record family proof,
intermediate cursor list or final-state invariant is assumed. This closes the joint semantic
state-assembly and terminal-resource restoration subtask for the currently accepted common-body
path. It does not add loop/call constructors to `ScopedRecursiveLowering.lowerWithScope`.

`ScopedLoopExit.loop_exit` instantiates the endpoint with the actual parsed guarded preparation
loop. Body-entry conditions are derived from the initial caller invariant. The stronger
`certified_from_empty` supplies a concrete initial cursor, allocation/record stores, resource
floors and fresh-name proof for every natural trip count, so the example is not merely an
implication with uninhabited context assumptions. The returned physical cursor is 3*n, record
and logical cursors are 2*n, and the syndrome cursor is zero. The returned state supports the
checked c[j] continuation read. Incorrect pitch and binder-capturing offsets are refused;
a conditional frame through the uncertain loop ancilla is also refused.

The actual OCaml `guard_composition` regression now derives two controls from the parsed loop
fixture at three trips. A post-loop frame through the uncertain ancilla must fail with the
specific escaping-preparation diagnostic. An unconditional post-loop preparation restores the
port, and the following conditional frame must use LogicalAncilla patch 6 at caller depth 0.
This catches accidental reuse of a branch-active cursor as the static reservation endpoint.
The emitted original fixtures remain byte-identical.

A further checked control, `root_imports_need_reentry`, records a dispatcher obligation that
must not be hidden by the assembled-state theorem. The old nested-body `Imports` predicate
requires imported bands to end before the outer relocation offset. Returning six root-depth
slots does not preserve that predicate with offset zero: it would assert 6 <= 0. The actual
OCaml continuation correctly allocates after those six slots. The dispatcher must establish
appropriate next-scope placement/import conditions or a direct unrelocated continuation proof;
it cannot reuse the earlier import premise unchanged. This is a proof/admission obligation,
not an observed OCaml miscompilation, and is within the existing M5 continuation scope.

Remaining M5: next-scope admission; common loop/call dispatcher synthesis of scopes and pitches;
nested loop families and gadget interfaces; production zero/single-trip admission; remaining
selector coverage; and the uniform whole-file quantum theorem. M1-M4 and M6-M8 retain their
recorded scope. No milestone is newly marked complete.

Validation: 20 new gates pass with standard Lean axioms. The integration build passes (4155
jobs), including the new concrete example, prior family consumer, saved guarded-loop quantum
proof and old loop-port return API. The three new Lean files pass the width/BOM/proof-escape
audit; the review script parses and the tracked diff passes whitespace checks.
Corpus regeneration compiles 31 inputs, with all 26 positive artifacts identical
and five negative controls unchanged. The seven source/target pairs and actual AST export pass;
source-effects tests pass. The strengthened OCaml guard controls pass and the fresh fixture
hash remains 00dd0f87ca5e659fa054d4e8908d534f7b06e02eb08f44242da17423b54bd7d3.
Logs are compiler/_scratch/m5-scoped-exit-state-*. The root imports and review script register
the new example. No production OCaml code, source language, staging, commit or push was changed
by this checkpoint.


### M5 progress: placed allocation readiness and a post-loop continuation (2026-09-10)

The root continuation import counterexample is resolved for common sequence lowering.
`PlacedAllocation.Ready` checks coverage, separation of actual relocated reservation bands,
and their upper frontier. It accepts an unrelocated caller whose old bands occupy [0, 2*n),
without requiring the false old import inequality 2*n <= 0. `PlacedParentCount` proves exact
parent deduplication from those placed bands, and `PlacedMeasurementReplay` constructs the
measurement matcher with the resulting merged-code parent count.

`PlacedSequenceReplay` propagates readiness and constructs replay through the accepted sequence
receipt. The old `ScopedSequenceRecords.Lowered.replay` statement is unchanged and now delegates
to this stronger proof after deriving readiness from its former assumptions. The shared
Conditions definition moved to `ScopedSequenceConditions`; there is no duplicate sequence
replay induction. `PlacedSparseReplay` constructs independent sparse producer acceptance,
returned contexts/resource floors/readiness, and sufficient-budget emitted decoding.

`ScopedLoopExit.loop_replay` exposes the existing loop derivation before certification; the
old `loop_exit` certificate API delegates to it without changing its statement. The actual
parsed `checked_loop_continuation.qppm` appends a definite T preparation and Z measurement
to the guarded loop. `ScopedLoopContinuation.certified_from_empty` composes the derived loop
outputs with the common continuation lowering for every natural trip count and source fuel.
It assumes no intermediate cursor histories or continuation import invariant. The final
logical, record, physical and syndrome cursors are 2*n+1, 2*n+2, 3*n+3 and 0. The `emitted`
theorem decodes the composed reference-lowering instructions at every sufficient syntax budget.

This universal theorem concerns the reference lowering of the actual parsed source. It is
not yet an all-parameter equality with the literal OCaml output: origin annotations and
arithmetic syntax still require a general connection. `LoopContinuationChecks` separately
checks the saved OCaml AST, source readback and printed target association, without importing
the reference-lowering proof. Its finite execution cases are zero, one and three trips;
negative controls remove merge |+> preparation, change the merged parent count or rewind the
post-loop allocation. These are explicit regression cases, not universal compiler refinement.

Remaining M5: propagate placed readiness through recursive guards/choices and loop/call
admission; add common loop/call dispatcher synthesis of scopes and pitches; support nested
loop families and gadget interfaces; cover production zero/single-trip admission and remaining
selectors; connect generated syntax to actual emission uniformly; and close the whole-file
quantum endpoint. M1-M4 retain their recorded contracts; M6-M8 remain open. No milestone is
newly marked complete.


Validation for this checkpoint: all 41 added proof gates pass with only standard Lean axioms.
The integration build passes (4165 jobs), including `ScopedLoopContinuation`,
`LoopContinuationChecks`, `FamilyBinderReentry`, `GuardedLoopQuantum` and `LoopPortReturn`.
The eleven independent artifact gates include exact source/target byte readback, surface
association, the three successful trip counts, three malformed-target refusals and the exact
eight-branch exit summary at three trips: reserved 7, ancilla[0] at LogicalAncilla patch 6,
and c[3] at record band [6,8). The standalone emitted file is
`FormalRV/Examples/CompilerExport/LoopContinuationFixture.qec`.

Fresh generation matches both saved continuation artifacts, and the original guard fixture
hash is unchanged. The corpus check compiles all 31 inputs: 26 positive outputs are identical
and five negative controls are retained. Seven artifact pairs plus the associated AST export
and the source-effects regression pass. The review script regenerates and hashes the new AST
and QEC, builds its proofs, and directly rechecks the external byte-readback module.
Ten changed Lean modules pass width/BOM/proof-escape checks; the review script parses and the
scoped tracked diff passes whitespace checks. A repository-wide whitespace scan also found
unrelated pending whitespace changes, which were left untouched.
Logs are `compiler/_scratch/m5-placed-continuation-*`. No production OCaml lowering rule,
source-language feature, staging, commit or push was changed by this checkpoint.


### M5 progress: recursive placed readiness, guards and choices (2026-09-10)

Placed allocation readiness now covers every current constructor of
`ScopedRecursiveLowering.Lowered`: basic scoped controls, sequencing, embeddings, scalar and
family guards, and parameter choices. `PlacedControlReplay` proves guard return preserves the
placed ledger and constructs dense replay. `PlacedControlHistories` derives canonical sparse
replay with exact record and active-port histories. `PlacedRecursiveAllocation` propagates
readiness through both reserved choice arms, their join and equivalent scalar environments.
`PlacedRecursiveHistory.correct_histories` carries this through the common recursive induction;
`histories_of_replay` and `certifies_histories` expose canonical histories and independent
producer acceptance together with emitted decoding at sufficient budgets.

The existing scoped control, sparse-history and recursive-history theorem signatures remain
unchanged. They delegate to the stronger placed proofs after deriving readiness from their old
premises. The moved target decoding helpers live in `ScopedControlSyntax`; their declaration
names and statements are unchanged. The main control and recursive history inductions each
have one implementation, rather than parallel old/new copies. This closes placed-readiness
propagation for the currently supported recursive constructors; it does not add loop or call
constructors to the executable common dispatcher.

The actual `checked_loop_choice_continuation.qppm` runs a guarded preparation loop, then
prepares/measures a fresh port, enters nested runtime guards and a zero-test parameter choice,
and finally restores and measures a definite port. `ScopedLoopChoiceContinuation` composes the
loop's derived exits with accepted common recursive lowering for every natural trip count and
source fuel. Returned logical/record/physical/syndrome positions are 2*n+5, 2*n+4, 3*n+6 and 0.
The uncertain ancilla[2] is refused by a subsequent unguarded frame; the restored ancilla[1]
is accepted. This is a uniform reference-lowering theorem for the actual parsed source, not
yet a uniform equality with the literal OCaml implementation.

The new fixture exposed two concrete surface-association omissions. `ArtifactSurface` now
renders the supported `.ite (.isZero value)` source form. Its printer normalization also
matches OCaml's existing clamp-idempotence rule: four nested `1 - ...` operations reduce to
two. The unchanged `foldIndex_correct` statement proves the updated algorithm preserves every
index value for arbitrary scalar/array environments; no cancellation of truncated subtraction
is assumed. The existing source/target association soundness statements remain checked. This
extends the surface comparison; it is not a full grammar/parser correctness theorem.

`LoopChoiceContinuationChecks` independently checks the actual exported AST and fresh source/QEC
bytes at zero, one and three trips. Negative variants omit merge |+> preparation, corrupt the
merged parent count, rewind the final allocation or replace the bounded else-arm count by n.
At three trips all 24 conservative replay exit candidates have reserved cursor 11, ancilla[1]
at LogicalAncilla patch 10 and c[4] at [8,10). Candidate histories include the independent
checker’s conservative nested-guard branches; they are not a claim of 24 physical outcomes.

Remaining M5: common loop/call dispatcher and entry/exit admission, automatic scope/pitch
synthesis, nested loop families and gadget interfaces, remaining selectors, uniform actual
emission correspondence and the whole-file quantum endpoint. M6-M8 remain open under their
existing contracts. The surface checker still does not constitute full grammar coverage.


Validation for recursive placed readiness: all 33 new proof gates pass with standard Lean
axioms, and the integration build completed successfully (4189 jobs). The 31-input corpus
check compiles every input, retains all five negative controls and leaves the 26 positive
outputs identical. Seven artifact pairs, the AST export and source-effects regressions pass.
Fresh generation matches all five saved guard/continuation artifacts. The scoped diff passes
whitespace checks, the review script parses, and the ten new/refactored Lean modules pass
width, encoding and proof-escape checks. Logs: `compiler/_scratch/m5-placed-recursive-*`.


### M5 progress: single-entry placed allocation for retained loops (2026-09-10)

`PlacedLoopAdmission` checks binder independence of reservation endpoints, relocation base and
retained ports. Its `transfer` theorem preserves the full moved ledger when the allocation
frontier advances. `iterations` derives readiness at every affine allocation slot from one
first-iteration readiness invariant. The slot test compares normalized index syntax, with
semantic equality proved for arbitrary scalar and table environments. The pitch can contain
`tablemax`; it must be free of the loop's own binder. Natural-valued pitches make the frontier
monotone, including a zero pitch. Body demand still needs its separate bound/order certificate.

`ScopedEffectLoopEntry.ready` preserves placed readiness through inferred effect masking.
`ScopedLoopBodyReentry.correct_placed` derives both output and reentry readiness from accepted
common recursive lowering and its generated source effects. The existing iteration induction,
exact context histories, escaping record-family/port exports and caller-return proof now have
placed-readiness endpoints. The original public signatures remain unchanged and delegate to
these stronger proofs. Each induction has one implementation.

`ScopedEffectLoopIterations.exit_admitted` composes that chain: a single entry allocation
invariant, executable binder checks and normalized slot identity replace the previous pair of
allocation/import premises quantified over every iteration. The theorem constructs canonical
whole-loop replay, returned allocation, caller-visible contexts and resource floors. It does
not assume iteration cursors or record/port histories. The remaining semantic conditions,
administrative-name freshness, resource ordering, entry cursor validity and return layout are
explicit premises; these have not been silently discharged or removed from M5's scope.

The parsed guarded-preparation example's existing `ScopedLoopExit.loop_replay` now uses this
endpoint for every natural trip count and arbitrary input cursor lists satisfying its entry
contract. Its public statement, downstream certificates and continuation proofs are unchanged.
This exercises the new path on the actual source AST, including skipped preparations. The
independent emitted OCaml checks remain the finite byte-associated regression checks described
above; this change does not establish general OCaml refinement.

Remaining M5 work is common loop/call dispatch and automatic remaining admission/scope/pitch
conditions, nested loop families and gadget interfaces, remaining selectors, uniform actual
emission correspondence, and the whole-file quantum endpoint. M6-M8 remain open. No milestone
is newly marked complete by this checkpoint.


Validation for retained-loop admission: all 12 added proof gates and the preserved public
proof gates pass with standard Lean axioms. The integration build succeeds (4190 jobs),
including both continuation examples, their independent emitted-artifact checks, recursive
choices, guarded-loop quantum checks and port-return checks. The parsed loop's universal
certificate and wrong-pitch, bound-offset, stale-conditional-port controls remain checked.
Fresh OCaml generation passes the guard/continuation controls and is byte-identical to all
five saved guard and continuation artifacts. Eight affected Lean modules pass width, BOM and
proof-escape scans; the scoped tracked diff passes whitespace checks. Logs are
`compiler/_scratch/m5-placed-loop-admission-*`. No production OCaml lowering rule or public
proof signature changed in this retained-loop admission step.


### M5 progress: generated loop budgets and executable retained-loop lowering (2026-09-10)

`IndexIncrement.generate` extracts an additive resource increment from emitted cursor syntax.
Its dependent certificate proves `after = before + amount` over natural-number indices in every
scalar/table environment. It never treats subtraction as cancellative arithmetic. The
`BoundedLoopSlot` generator passes that increment through `SymbolicBoundWalk`, checks the
normalized affine slot identity, and returns binder-freedom and adjacent-iteration ordering
proofs. `ScopedLoopBudget.generate` does this in all four resource namespaces and checks the
relocation offsets and logical return layout.

`ScopedEffectLoopIterations.exit_budgeted` consumes the generated budget. It no longer requires
per-iteration resource ordering, separate numeric pitch bounds, caller-supplied affine slot
identities or separate offset/return-layout proofs. It retains the existing semantic body
conditions, entry validity, name freshness and caller allocation contract. The original public
endpoints remain unchanged. The parsed `ScopedLoopExit.loop_replay` now uses this endpoint for
every natural trip count. Its budget generator recovers physical/record/syndrome/logical pitches
3/2/0/2. A new kernel-checked negative control rejects a compressed physical slot.

`ScopedLoopLowering.lower` proposes pitches from a probe at zero resource positions, constructs
all four actual body positions from those pitches and the caller, and lowers again. Crucially,
the final result is accepted only if `ScopedLoopBudget.generate` validates that second body's
actual increments and layout. The probe is a proposal mechanism, with no assumed semantic
correctness. This prevents an inaccurate proposal from becoming an unchecked allocation proof.
The generator also creates the loop binder scope and checks retained binding freedom, base
freedom, allocation-ledger admission and lexical freshness. Its dependent `Result.correct`
derives loop replay and the complete caller return; `Result.decoding` derives retained emitted
syntax directly from the same accepted receipt. Neither is a proof of the literal OCaml compiler.

`GeneratedScopedLoop` applies this executable path to the actual parsed guarded-preparation
source. It proves generator acceptance and entry-state agreement via a kernel-checked data
comparison with a proved soundness theorem. Direct replay checks cover zero, one and three
trips, and emitted decoding is uniform. The general result's body semantic conditions remain
explicit inputs: these finite checks are not presented as universal discharge of those inputs.
An attempted direct normalization of the entire proof-carrying receipt was too expensive;
proofs now avoid that redundant structural comparison. The existing parsed-loop universal
proof separately exercises the generated budget endpoint, with its body conditions proved.

Remaining M5 work is integration of this constructor and calls into the common recursive
walk, automatic body-condition/entry admission and name obligations, nested loop families and
gadget interfaces, remaining selectors, uniform actual emission correspondence, and the
whole-file quantum endpoint. General coverage of pitch proposal and budget acceptance is also
not proved: unsupported or mismatched proposals are rejected. M6-M8 remain open, and no
milestone is newly marked complete.


Validation: all 23 new proof gates pass with only standard Lean axioms. The integration build
succeeds (4195 jobs), including the new executable-loop example, both continuation examples,
the independent artifact checks, recursive choices, guarded-loop quantum checks and port return.
The fresh OCaml corpus review compiles all 31 inputs; 26 positive outputs remain identical and
five negative controls are retained, with zero writes. Fresh guard/continuation generation
passes and matches all five saved artifacts byte-for-byte. Seven changed Lean modules pass
width, encoding and proof-escape scans; no exploratory evaluation remains. The review script
parses, includes the new generated-loop module, and the scoped tracked diff passes whitespace
checks. Logs: `compiler/_scratch/m5-generated-loop-budget-*`. No production OCaml lowering
rule was changed; no staging, commit or push was performed in this checkpoint.


### M5 progress: generated semantic conditions and universal loop certification (2026-09-10)

`ScopedConditionPlan` extracts a first-order obligation list from each accepted scoped receipt.
It records measurement declaration keys and moved operands, rotation workspace bands and
moved axes, and lexical scopes required by family selectors. Soundness is proved through the
sequence, control and common recursive constructors, including embeddings, nested guards and
both parameter-choice arms. The condition plan comes from the same lowering derivation as the
emitted program; no independently supplied operation history is used.

`ScopedConditionAdmission` checks that plan uniformly. Measurement factors must be nonempty,
the exact required declaration must be present, and their pairwise commutation must follow
from equal axes, distinct families or certified separation of patch/logical indices. Rotation
bands use the existing proved index comparison and the same nonempty/commutation checks.
Required lexical ranges must match caller-held ranges up to proved index normalization.
Every accepted plan implies the original semantic `Lowered.Conditions` for every environment
holding the available ranges. This is a sound sufficient checker, not a completeness theorem
for arbitrary symbolic arithmetic or every valid program. It does not change OCaml acceptance.

`ScopedLoopLowering.Result.admit` exposes the computed plan check. `Result.conditions` proves
its local semantic consequence; `Result.correct_admitted` consumes the admitted plan directly
and generates all per-iteration body conditions within the general loop correctness proof.
The old `Result.correct` contract remains available. Entry validity, caller allocation, held
lexical ranges and administrative name freshness remain explicit inputs at this endpoint.

The actual parsed `GeneratedScopedLoop` now has a universal `replay` theorem and
`certified_from_empty` for every natural n and every source fuel. Its obligation plan is
kernel-checked once; the only range proof is that an executing loop iteration lies within
[0,n). The earlier finite zero/one/three-trip tests and uniform emitted decoding remain checked.
New negative controls reject removal of the merged-code declaration or the required lexical
scope. Thus the generated-loop example no longer relies only on finite execution tests for
its source correspondence. The separate OCaml emitted-artifact checks retain their documented
finite scope, and uniform literal-OCaml refinement is still open.

The proof interface avoids specializing the large recursive condition type at each example
call. One superseded Lean worker was stopped after it continued checking obsolete source and
consumed about 50 GB; the current admitted-result proof checked successfully. No correctness
assumption, axiom or theorem statement was weakened to address that elaboration problem.

Remaining M5: common recursive loop/call integration, automatic initial-entry and name
obligations, completeness of the condition and pitch checks for the intended source forms,
nested loop families and gadget interfaces, remaining selectors, uniform actual emission
correspondence, and the whole-file quantum endpoint. M6-M8 remain open. No milestone is newly
marked complete by this checkpoint.


Validation: all 22 new proof gates pass with standard Lean axioms, and the integration build
succeeds (4197 jobs). This includes the universal generated-loop proof, its emitted decoding,
the two new refusal controls, both continuation examples, independent emitted-artifact checks,
recursive choices, guarded-loop quantum checks and port return. The refreshed OCaml corpus
compiles all 31 inputs, leaves all 26 positive outputs identical, preserves five negative
controls and performs zero writes. Five regenerated guard/continuation artifacts match their
saved bytes exactly. The four affected Lean modules pass width, encoding and proof checks;
no exploratory evaluations remain. Logs: `compiler/_scratch/m5-scoped-condition-admission-*`.
No production OCaml rule or existing public theorem signature was changed, and no staging,
commit or push was performed in this checkpoint.


### M5 progress: caller-derived loop entry and checked binder hygiene (2026-09-10)

`BoundedLoopSlot.Certificate.initial` and `ScopedLoopBudget.Certificate.initial` prove that
all four generated resource cursors evaluate to the caller's cursors on the first iteration.
The logical equality includes the allocation offset and does not assume a concrete trip count
or synthesis table. `ScopedLoopBinderContext.enter` transports active port and record-family
tracking from the caller environment into the loop binder, using the checked effect mask.
`PlacedLoopAdmission.enter` separately transports the retained reservation ledger and its
separation/room guarantees. Reserved bands remain distinct from branch-active ports.

`ScopedLoopLowering.lower_ledger` proves ledger preservation from successful executable
lowering. This fact cannot be inferred for an arbitrary hand-constructed `Result`, whose
positioned state is not constrained to retain that ledger. The new `Result.initial_ready`
therefore consumes this equality, and `correct_lowered` derives it from the accepted-lowering
equation. `Result.initial_context` derives the initial source context and resource floors
from the caller invariants and generated budget. The caller no longer supplies proofs about
first-iteration compiler internals. Existing public theorem signatures remain available.

`ScopedLoopEnvironment` provides a sufficient executable binder-hygiene check. It excludes
the reserved `rv_g`/`rv_e` name prefixes, requires binder-independent upper limits, and checks
that retained outer lexical ranges do not depend on or shadow the new binder. Its soundness
proof derives administrative-name freshness and the extended lexical range at every executing
iteration. `ScopedLoopLowering.correct_scoped` combines that check with the generated semantic
condition plan and caller-derived entry. No per-iteration condition, name, lexical-range,
allocation, resource-ordering or history proof is supplied to this endpoint. Caller input
invariants, caller lexical ranges, code/declaration contracts and initial administrative-name
freshness remain explicit; the theorem does not assert arbitrary callers are valid.

The actual parsed guarded-preparation example now uses `correct_scoped` in its universal
replay and certification proofs. It no longer uses the manually described positioned-entry
invariant or a bespoke per-iteration scope/name proof. Existing public entry-shape and scope
lemmas remain as compatibility/regression facts. New kernel checks accept its hygiene and
reject both reserved-name prefixes, shadowing of an outer range, and a binder-dependent upper
limit. The zero/one/three-trip checks and uniform retained-syntax decoding remain in place.

This closes automatic initial-entry and per-iteration name/range admission for this generated
loop path. Remaining M5 work includes integrating loops/calls into the common recursive walk,
nested families and gadget interfaces, remaining selectors, coverage of the sufficient
condition/pitch/hygiene checks for the intended source forms, uniform actual OCaml emission
correspondence, and the whole-file quantum endpoint. M5-M8 remain open. No production OCaml
lowering rule was changed and no milestone is marked complete at this checkpoint.

Validation: all 18 new proof gates pass with standard Lean axioms. The final integration build
succeeds (4198 jobs), including universal generated-loop replay, hygiene refusal controls,
both continuation examples and their independent artifact checks, recursive choices,
guarded-loop quantum checks, artifact controls and port return. The refreshed OCaml corpus
compiles all 31 inputs; all 26 positive outputs are identical, five negative controls are
preserved and zero outputs are written. Fresh guard/continuation generation matches all five
saved artifacts byte-for-byte. All seven affected Lean modules pass width, encoding and
proof-escape scans. Logs: `compiler/_scratch/m5-loop-entry-*`. No staging, commit or push was
performed in this checkpoint.


### M5 progress: checked program dispatcher and generated continuations (2026-09-10)

`ScopedProgramLowering.lower` recursively dispatches source sequences, retained range loops,
and common recursive blocks. A range invokes the existing checked loop generator at a fresh
body depth and returns at the enclosing depth; the next source node receives that actual
returned state and administrative-name counter. Blocks reuse the existing common lowering
for choices, guards, embeddings and primitive sequences. Every accepted block includes a
checked condition plan, and every range includes the accepted lowering equation, source-index
translations, condition plan and hygiene checks. Instructions are relocated exactly once.
No handwritten split of a parsed program or guessed loop return state is part of this API.

`ScopedLoopReservation.ready` proves that the summarized loop reservation preserves placed
allocation safety at arbitrary relocation offsets. Both old reservations and the new envelope
remain below the next cursor; only actually prepared imported ports receive coverage.
The dispatcher's `Lowered.ready` threads this fact with existing recursive-block readiness.
`Lowered.correct` composes source replay and returned context/resource invariants by induction
on the accepted dispatcher receipt. `Lowered.decoding` constructs the corresponding retained
target derivation, and `Lowered.certifies` packages checker success, returned allocation/context
invariants and uniform target expansion for all sufficient budgets. Caller invariants, code
contracts, initial scope validity and administrative-name freshness are still required.

`GeneratedScopedProgram` applies this walk to three actual parsed sources: example 19's loop
followed by nested runtime guards and a parameter choice, example 18's simple post-loop
preparation/measurement continuation, and `AffineLoopRecordsFixture`'s strided producer and
consumer loops with lower bound 1. All three have certification theorems for every natural n
and every source fuel, plus uniform emitted decoding for the dispatcher's instructions.
Example 19's computed terminal resources agree with the prior independent continuation proof.
New controls reject a missing merged declaration, an uncertain output-port read, an affine
reader whose upper bound exceeds its producer, and a shifted reader outside the producer's
stride. A later definitely prepared port remains accepted. The older independent OCaml AST
and byte-association checks remain in the integration suite with their documented scope;
these universal reference-lowering theorems do not establish uniform literal-OCaml refinement.

Review identified a concrete dependency for general nested loops: `ScopedScalarHistory.decode`
omits `.loop` exports, and its `recursive_prefix` theorem guarantees only scalar rows for the
current body walk. Extending that body walk with nested loops would invalidate the scalar
prefix premise; it cannot safely reuse the current family-return proof. The production OCaml
`Rules1.lift_exports` retains an explicit unsupported-escape barrier for nested-loop output.
The dispatcher continues to refuse unsupported nested bodies. A faithful nested summary and
its histories, rather than silently dropping those writes, is required before adding nested
loop constructors. This is recorded as remaining work, not a reduced completion criterion.

Remaining M5: arbitrary recursive placement of loops under guards/choices/embeddings, nested
record summaries, gadget calls/interfaces, remaining selector coverage, intended-form coverage
of sufficient admission/budget checks, uniform actual emitted-file correspondence, and the
whole-file quantum endpoint. M6-M8 remain open. Existing theorem signatures and docstrings
were preserved. The new example is registered in `FormalRV.lean` and the example-review script.
No production OCaml rule was changed, and no staging, commit or push was performed.

Validation: 22 new proof gates pass with standard Lean axioms. The integration build succeeds
(4202 jobs), including the three newly dispatched programs, their universal reference proofs,
refusal controls, previous generated-loop and continuation proofs, independent actual-artifact
checks, affine-loop quantum checks, recursive choices, guarded-loop quantum and port return.
The final focused build succeeds (4004 jobs). The OCaml corpus again compiles all 31 inputs,
with 26 identical positive outputs, five preserved negative controls and zero writes. Fresh
guard/continuation and affine exports match all seven saved artifacts byte-for-byte. The three
affected Lean files pass width, encoding and proof-escape checks; the review script parses.
Logs: `compiler/_scratch/m5-program-dispatch-*`. The full review script and whole-repository
build were not rerun; the integration targets above define this checkpoint's validation scope.


### M5 progress: recursive record-summary semantics and exact history bridge (2026-09-11)

`RecursiveRecordSummary.Summary` retains arbitrary nested ranges, sequential subprograms,
optional guarded execution, relocation and existing scalar/family leaves. A summary represents
newest-first histories while source sequences and loop iterations execute in chronological
order. Inner bounds are evaluated in the current outer environment before binding the inner
variable. A requested source-record index is fixed before descending through binders, avoiding
capture by a reused inner name. `Represents` describes actual guarded histories; skipped guards
produce no writes, and distinct iterations may take different branches.

The environment-indexed `read` has a proved latest-writer contract for every represented
history. Later iterations and later statements take priority, unknown guarded writes block
stale fallback, and relocation shifts record pairs without changing source keys. The semantic
reader may enumerate iterations at a concrete environment; it is not a claim that the compiler
may unroll parametric programs. The retained summary itself contains range syntax. Symbolic
nested selector synthesis remains a separate integration obligation.

`RecursiveRecordHistory.fromScoped` includes every origin-tagged export, including `.loop`
exports. Its `scoped_delta` theorem converts exact scoped histories while fixing the incoming
record store. Sequential and range composition reconstruct the final store from actual
predecessor paths, preserving duplicate keys, optional writes and iteration-before-site order.
`range_return` removes the scalar-prefix restriction from the record-summary history argument.
`ScopedRecursiveRecordSummary.correct` obtains these summary executions from the existing
accepted common lowering and canonical replay, with no supplied measurement history. The
existing scalar-only return APIs and public theorem signatures remain unchanged.

`ScopedLoopRecursiveRecords.execution` now obtains the range summary and its exact executions
from an accepted `ScopedLoopLowering.lower` result. It derives initial readiness and every
iteration's lexical conditions, resource ordering and branch history. Its conclusion relates
each final record store to an actual input cursor; it does not assume initial stores are empty.
`ScopedProgramRecords.correct` composes these executions through the existing program dispatcher,
including retained loops, common blocks and source sequences. `certifies` returns one certificate
with the record executions, caller return invariants, allocation readiness and uniform emitted
decoding. Neither endpoint asks callers to supply intermediate histories or scalar-prefix proofs.
The existing contexts still use their original lookup representation; these summaries accompany
that verified path and do not yet extend nested-loop or symbolic-selector acceptance.

Both `GeneratedScopedLoop.certified_records_from_empty` and
`GeneratedScopedProgram.certified_records_from_empty` exercise these endpoints on actual parsed
guarded-preparation and loop-plus-choice examples, for every natural trip count and source fuel.
The summaries and their branch histories are generated from their accepted lowering receipts.

The new actual OCaml example `compiler/examples/checked_nested_records.qppm` has outer
range [0,n), inner range [0,i+1), a definite c[0] measurement and a guarded m[0] measurement.
Its exported `.qec` retains both loops and the guard. `NestedRecordSummaries` reads both full
measurement protocols from the actual target AST, checks the source and target skeletons,
and uses their exact output bands in the summary. Universal theorems cover every natural n,
every guarded-write pattern and every initial record store: when the loop executes, c[0]
selects the last inner iteration of the last outer iteration. These are record-history and
lookup theorems, not a universal quantum correspondence theorem for the literal OCaml output.
Separate independent sparse source/target replay checks cover n = 0, 1 and 2. Refusal controls
cover an optional m[0] read, missing |+> preparation and an incorrect merged-code declaration.
The example also checks fresh source/QEC bytes and their full surface association.

The nested-summary representation and its exact history semantics are now provided. M5 still
requires migration of the lowering/return/selector contexts to consume recursive summaries,
recursive loop constructors under all source contexts, gadget calls/interfaces, remaining
selector and admitted-form coverage, uniform emitted-file correspondence, and the whole-file
quantum endpoint. No nested compiler constructor has been declared complete by this work.
M5-M8 remain open. No production OCaml lowering rule, existing theorem signature or existing
docstring was changed. The new fixture is included in Dune's test alias and in the example
review's regeneration/hash checks; its Lean checks and the compiler-history bridge are
registered in the root imports and review build targets.

Validation: all 40 new proof gates pass with standard Lean axioms. The final integration build
succeeds (4209 jobs), including recursive-summary semantics, the common/loop/program history
bridges, both new universal generated-certificate checks, nested actual-artifact checks,
previous continuation/affine-loop proofs, guarded-loop quantum checks, artifact mutations and
port return. The OCaml corpus compiles all 31 inputs: 26 identical positive outputs, five
preserved negative controls and zero writes. Fresh export of the new nested example matches
both saved artifacts byte-for-byte. The eight affected handwritten Lean modules pass width,
encoding and proof-escape checks; the review script parses and the scoped Git whitespace
check passes. Logs: `compiler/_scratch/m5-recursive-record-*`. The complete review script and
whole-repository build were not rerun. No staging, commit or push was performed.


### M5 progress: symbolic selectors for recursive record summaries (2026-09-11)

`RecursiveRecordSelector.resolve` is a proof-producing symbolic lookup. It walks summary syntax,
not a parameter-instantiated iteration list. It retains one output band expression, substitutes
producer binders simultaneously, and leaves the requested source index in the reader environment.
Nested bounds are evaluated before their binders are installed, including a binder shadowing its
own outer name. Sequential lookup checks later statements first; a possible matching guarded
write blocks fallback. Relocation is applied only to selected record bands. Existing unbound
scalar/family leaves reuse the previous checked lookup infrastructure.

The range rule checks nonemptiness from natural-index inequalities and the held lexical scope,
then requires a definite writer in the final iteration. An independently proved empty range is
a miss. A last iteration that misses is not enough to prove the whole range misses: an earlier
iteration may have written the record. The producer refuses that case. `Read.latest`, `Read.lookup`
and `Read.execution` prove the generated selector against every represented branch history and
arbitrary initial records, including summaries returned by the checked compiler.

`NestedRecordSelectors` exercises the actual OCaml example 20 and its full exported bands. One
symbolically generated selector is correct for every positive outer trip count, every guarded
write pattern and every initial store; its band equals the final inner iteration's c[0] band.
Controls cover missing nonempty evidence, uncertain m[0], binder capture, a shadowed bound,
empty ranges, an empty final inner loop with an earlier writer, and possible guarded overwrites.
The earlier writer in that empty-final-iteration control is independently checked by the semantic
reader, so the refusal marks an actual coverage gap rather than an empty history.
The scope assumption for a post-loop hit is explicit: the loop must execute. Zero-trip behavior
continues to be checked separately against the actual program.

`GeneratedRecordSelectors` consumes the summaries generated by the existing accepted compiler
for the guarded-preparation loop and the loop-plus-choice continuation. Its universal theorems
select c[n-1] after a positive loop and c[n+1] after the continuation. The replay certificate and
all final histories come from the compiler theorems, not supplied histories or sampled outcomes.
These endpoints preserve every branch of the generated certificate.

This closes symbolic last-iteration selection and its semantic connection to generated records;
it does not complete general recursive lookup or nested compiler acceptance. Indexed writers
requiring an earlier iteration, substitution into older flat family leaves, ranges whose final
iteration misses, and additional valid nonempty inequalities still need coverage. Compiler
contexts must install the recursive summary/selector representation, with recursive lowering
under every supported source context and gadget interfaces. Uniform literal OCaml emitted-file
correspondence and the whole-file quantum endpoint also remain open. M5-M8 remain open. No
production OCaml rule, existing theorem signature or existing docstring was changed.


Validation: all 28 new proof gates pass with standard Lean axioms. The final integration build
succeeds (4212 jobs), including symbolic selection, universal generated-certificate record
checks, nested artifact checks, previous scoped/affine continuation proofs, guarded-loop quantum,
artifact mutations and port return. The OCaml corpus compiles all 31 inputs, with 26 identical
positive outputs, five preserved negative controls and zero writes. Fresh nested, guard and
continuation exports match all seven saved artifacts byte-for-byte. The three new Lean modules
pass width, UTF-8 and proof-escape checks, and the review script parses. The new example targets
are registered in the root imports and review script. Logs: `compiler/_scratch/m5-recursive-selector-*`.
The complete review script and whole-repository build were not rerun. No staging, commit or push
was performed.


### M5 progress: indexed selection over retained scalar-row ranges (2026-09-11)

`RecursiveRecordRows.produce` derives scalar rows from a summary's empty, scalar, sequence,
optional and relocation forms. `Rows.history` reconstructs each actual outcome and preserves
newest-first statement order; skipped guards contribute false outcomes with weakened certainty.
`Rows.range` proves that every represented execution of a retained range over those rows has
exactly the existing `RecordFamilies` family semantics, with zero additional pitch/base because
the generated row bands already carry their positions. Nested ranges and family leaves are
refused by this row conversion rather than silently flattened or omitted.

`RecursiveRecordSelector.indexed` consumes that bridge and the existing single/multiple-writer
family receipts. The common `resolve` now tries this checked path for a range in an unbound
reader environment before its last-iteration fallback. `Read.latest` covers the new constructor:
an indexed hit names the actual newest writer across all iterations and all permitted outcomes.
Optional rows retain their barriers, and relocation still shifts the emitted band exactly once.
The existing public theorem signatures and docstrings were preserved; an inline note identifies
the indexed rule as an extension of the original last-iteration rule.

`IndexedRecordSelectors` extracts the producer prefix from the actual parsed
`compiler/test/fixtures/translation/AffineLoopRecords.qppm`, then uses accepted program lowering
and the generated recursive summary. Its uniform endpoint covers every n, every reader index
1 <= j <= n, and every source fuel: the generated replay certificate's final c[2*j+1] record
points to the symbolically selected band. The proof derives all histories from the compiler.
First, middle and last trip checks show bands [0,2), [2,4) and [4,6) for n=3. A reader range
extending beyond the producer and a missing lexical scope are rejected.

Additional checked controls exercise competing scalar rows: a later iteration beats a newer
statement from an earlier iteration; newer statements win within the same iteration; a possible
later-iteration write blocks a stale candidate; and an outer relocation adds its offset once.
These controls test the family bridge's ordering/certainty obligations. The universal actual
example theorem covers the producer prefix, not the consumer loop or final measurement of the
whole affine file; existing whole-file proofs remain separate regression targets.

This closes indexed selection for unbound ranges with supported scalar-row bodies. General
nested indexed lookup, capture-safe substitution into flat family leaves, ranges whose last
iteration misses, and wider arithmetic admission still need coverage. Recursive summaries and
selectors must also be installed in the compiler contexts, with recursive lowering under every
source context and gadget interfaces. Uniform literal OCaml correspondence and the whole-file
quantum endpoint remain open. M5-M8 remain open. No production OCaml lowering rule was changed.


Validation: all 22 new proof gates and the extended selector proof gates pass with standard
Lean axioms. The final integration build succeeds (4214 jobs), including the new indexed
example, previous nested/last-iteration selectors, generated program histories, affine and
scoped continuation proofs, guarded-loop quantum checks, artifact mutations and port return.
The OCaml corpus compiles all 31 inputs, with 26 identical positive outputs, five preserved
negative controls and zero writes. Both freshly exported affine artifacts match their saved
versions byte-for-byte. The three affected handwritten Lean modules pass width, encoding and
proof-escape checks; the review script parses. The new example is registered in the root imports
and review build targets. Logs: `compiler/_scratch/m5-indexed-record-*`. The complete review
script and whole-repository build were not rerun. No staging, commit or push was performed.


### M5 progress: capture-safe substituted record families (2026-09-11)

`CallBinderSubstitution` proves simultaneous substitution commutes with binding an inner-loop
variable when retained replacement expressions do not capture it. Shadowed formal bindings are
removed from the body substitution. Bounds, allocation pitch and base retain the full outer
substitution, because they are evaluated before entering the inner binder. The proof preserves
first-binding precedence and handles every index form, including finite table maxima.

`RecordFamilySubstitution.represented` transports the complete family history under this checked
substitution. The same outcome function has the same certainty obligations and produces exactly
the same ordered writes, source keys and allocation bands. `RecursiveRecordSelector.Read.latest`
covers the new family and indexed-range receipts; `resolve` now constructs them for nonempty
outer substitutions. The query remains in the reader environment. Existing public theorem
signatures and docstrings are preserved.

The new actual OCaml example `checked_nested_indexed_records.qppm` retains an outer range
0 <= i < n, an inner range 0 <= j < i+1, writes c[2*j+1], and a guarded m[0] write. Testing its
substitution exposed missing arithmetic coverage for n <= (n-1)+1. `SymbolicSelectorRange` now
checks the general literal restoration inequality x <= (x-a)+b when a <= b, with a Lean proof
valid also at zero. It does not cancel truncated subtraction as integer subtraction.

`NestedIndexedRecordSelectors.actual_lookup` proves the symbolic result for every n and k < n,
every permitted guard outcome function, and every initial record map. Its histories retain
actual exported protocol bands. For n=3, the first, middle and last inner writers in the final
outer iteration occupy [24,26), [28,30) and [32,34). Source and target text association, exact
loop/guard protocol shapes, and independent whole-program replay at n=0,1,2 are checked.
This uniform history theorem is not a universal quantum replay theorem for the nested file;
its full quantum checks remain the stated finite instances.

`RecordSubstitutionControls` checks flat-family substitution, shadowed body variables, duplicate
formal precedence, and pre-binder bounds/pitch/base. Capturing replacements, including capture
inside tablemax, and uncertain writers are refused. A negative arithmetic control retains the
counterexample to cancelling more than is restored. All new example/proof gates and the broader integration build pass. M5-M8 remain open.
The current recursive selector still conservatively refuses capture, unsupported nested writer
patterns and ranges whose final iteration misses. Recursive summaries and selectors have not
yet replaced the production compiler contexts. Recursive lowering beneath every source form,
gadget interfaces, uniform OCaml emitted-file correspondence and the whole-file quantum
endpoint remain outstanding.


Validation: all 45 new proof gates pass with standard Lean axioms. The final integration build
succeeds (4219 jobs), including substituted and nested indexed lookup, previous generated
histories/selectors, scoped and affine continuations, guarded-loop quantum checks, artifact
mutations and port return. The OCaml corpus compiles all 31 inputs: 26 identical positive
outputs, five preserved negative controls and zero writes. Fresh nested-indexed and affine
exports match all four saved artifacts byte-for-byte. The six affected handwritten Lean files
pass width, UTF-8 and proof-escape checks. The review script parses, and the new fixture and
proof targets are registered for export/regeneration and review. Logs:
`compiler/_scratch/m5-family-substitution-*`. The complete review script and whole-repository
build were not rerun. No staging, commit or push was performed.


### M5 progress: accumulated record contexts drive conditional compilation (2026-09-11)

`RecursiveRecordConditional.lower` selects a record from the accumulated recursive summary and
lowers frame operands through their existing origin-aware port context. Its record band is
already placed; only operands are relocated. The accepted receipt supplies exact source
matching, canonical sparse replay and emitted-instruction decoding. It preserves the actual
allocation and record cursors, including paths with previously unused reservation slots.

`RecordContextLowering.lower` now threads that summary alongside the checked resource state
through source sequences. Existing admitted blocks and retained ranges append the summaries
generated by `ScopedProgramRecords`; following conditional frames consume the accumulated
summary through the new selector. The initial summary is derived from the caller's scoped
record context. `Lowered.correct` derives every intermediate and returned context, while
`Lowered.certifies` constructs the same canonical replay certificate and uniform emitted-syntax
decoding. No intermediate record history, selected band or per-statement replay is supplied.
Existing public theorem signatures and docstrings are preserved.

The actual new `checked_recursive_record_consumer.qppm` writes c[2*i+1] in n+1 loop trips,
then conditionally frames data[0] using c[1] and performs a final measurement. This exposed an
OCaml coverage bug: `idx_in_range` could not prove the first trip exists under a symbolic
positive bound. Its comparisons now split natural expressions into residuals and literal
offsets, using the sufficient inequalities proved by `SymbolicSelectorRange.leq_sound`. The
actual compiler selects cRec[0,2) for the post-loop consumer. This does not claim that the
uniform OCaml normalizer/parser-to-Lean correspondence has been completed.

`GeneratedRecordContext.certified` compiles this entire parsed program through the new
dispatcher and constructs its replay, returned recursive context and syntax decoding for
every natural n and every source fuel. Independent whole-file replay checks use the actual
export at n=0,1,3; a mutation selecting the wrong trip is refused. The OCaml regression also
refuses a possibly empty producer, an unproved second trip, an absent even-numbered slot and
a guarded producer, and checks natural-bound corner cases. `emitted_surface` also proves
symbolic normalized program-text agreement with the actual QEC body after removing explicit
skip lines. This is a printed-program check, not a proof that printing is injective on internal
origin annotations or a universal parser/emitter theorem.

This installs recursive record consumption at program-sequence conditional boundaries. It
does not install the new context inside every legacy block, guard/choice/embedding, loop body
or gadget interface. Those forms still delegate to their existing checked lowering paths,
and general nested-loop/call acceptance remains open. The OCaml context representation still
uses its existing family/opaque exports. General parser/emitter correspondence and whole-file
quantum completion remain open. M5-M8 are not complete.


Validation: all 25 new Lean proof gates pass with standard axioms. The integration build
passes (4223 jobs), including the new compiler-context endpoint, previous nested/indexed
selectors, generated histories, scoped continuations, guarded-loop quantum checks, artifact
mutations and port return. The complete OCaml `dune runtest --force` suite passes, including
the new actual consumer regression and existing alias/guard/allocation controls. The corpus
compiles all 31 inputs with 26 identical positive artifacts, five preserved negative controls
and zero writes. Fresh consumer, nested-indexed and affine exports match all six saved Lean/QEC
artifacts byte-for-byte. The three new handwritten Lean modules pass width, encoding and
proof-escape checks; the review script parses, and fixture regeneration/hash checks and the new
proof target are registered. Logs: `compiler/_scratch/m5-record-context-*`. The complete review
script and whole-repository Lean build were not rerun. No staging, commit or push was performed.


### M5 progress: recursive record contexts return through runtime guards (2026-09-11)

`RecordContextLowering.lower` now handles non-frame runtime guards recursively. Their bodies
can contain retained loops, subsequent indexed consumers, sequences and further guards through
the same dispatcher. `RecursiveRecordGuard` constructs the selector receipt and exact retained
syntax decoding. The existing public `correct` and `certifies` signatures remain unchanged.
The stronger `correct_histories` derives an actual predecessor and exact recursive-context
extension for every returned cursor; callers do not supply body histories or guard summaries.

`RecursiveRecordExtension` extracts the appended history along the context's sequence spine.
Its execution and composition proofs preserve arbitrary imported summaries. Guard return wraps
only this generated suffix in `optional`: taking the guard uses the body's exact extension;
skipping it contributes no writes. `ScopedProgramGrowth` proves export suffixes and all four
resource-ordering bounds from accepted blocks, ranges and sequences, including zero-trip loops.
These facts connect the new guard constructor to the existing sparse allocation-return proofs.
Reserved allocation bands remain distinct from the ports active on each outcome branch.

The actual `checked_guarded_record_context.qppm` first writes c[0], then guards a retained
n+1-trip loop writing c[2*i+1] and an inner conditional frame using c[1]. Outside the guard it
frames on the original c[0] and performs a final measurement. The example exposed a missing
Lean obligation: the selector could not prove that the optional strided family leaves c[0]
untouched, although OCaml already compiled the program correctly. `RecursiveRecordDisjoint`
now proves sufficient strict-natural-inequality and register-disjointness checks over recursive
histories. Its loop rule explicitly requires the query to be free of the producer binder.
`RecursiveRecordSelector` consumes this receipt before attempting indexed range selection.
Overlapping and capturing queries are refused. Opaque family leaves and inequalities outside
this sufficient check remain conservative refusals; this is not a completeness theorem for
symbolic arithmetic or general family disjointness.

`GeneratedGuardedRecordContext.certified` constructs replay, the returned recursive record
context and emitted decoding for every natural n and source fuel from the actual parsed source.
The emitted normalized program text matches the actual symbolic QEC body after removing explicit
skip lines. Independent actual-target replay checks n=0,1,3, including both guard branches.
Wrong imported selectors, escaped optional writers and missing merged-code declarations are
refused. Direct controls check disjoint c[0], overlapping c[1] and a query captured by binder i.
The OCaml regression checks actual inner cRec[2,4) and outer cRec[0,2) selectors, and refuses an
escaped optional writer in addition to its earlier four negative controls.

This closes recursive runtime-guard return for the new dispatcher, including the retained-loop
producer/consumer example. It does not close general recursive loop-body construction,
parameter choices/embeddings through the new context, gadget interfaces, uniform correspondence
with OCaml/parser/emitter code, or the whole-file quantum endpoint. M5-M8 remain open. Printed
artifact agreement remains distinct from injectivity of printing on internal origin annotations.

Validation: all 37 new Lean proof gates pass with standard axioms, and the broader integration
build passes (4229 jobs). It includes the new guarded compiler endpoint, previous generated
contexts/histories, nested indexed and substituted selectors, scoped/affine continuations,
guarded-loop quantum checks, artifact mutations and port return. The full OCaml
`opam exec -- dune runtest --force` suite passes. The corpus checks all 31 inputs: 26 identical
positive artifacts, five preserved negative controls, zero writes. Fresh guarded, sequential
consumer and nested-indexed exports match all six saved Lean/QEC artifacts byte-for-byte.
Seven affected handwritten Lean modules pass width, UTF-8 and proof-escape checks. The review
script parses; the new fixture is registered for fresh export, regeneration and hash checks,
and its proof module is registered in the root and review targets. Logs:
`compiler/_scratch/m5-guarded-context-*`, `m5-record-disjoint-*`, and
`m5-guarded-record-example*`. The whole-repository build and full review script were not run.
No staging, commit or push was performed.


### M5 progress: parameter choices return recursive record contexts (2026-09-11)

`RecordContextLowering.lower` now recursively lowers both parameter-choice arms, including
retained-loop producers and their later indexed consumers. It derives right-arm entry from the
left arm's reservations, joins caller imports with only the newly generated optional histories,
and emits the two retained choice loops with threaded administrative names. The existing public
correctness and certification signatures are preserved. `correct_histories` constructs replay,
returned sparse contexts, resource floors and exact record extensions from the chosen arm;
`decoding` constructs both target-loop derivations uniformly in the parameter environment.
No arm history, branch summary or target decoding witness is supplied by the caller.

`SourceContextTransport`, `SourceExpansionTransport` and `SourceReplayTransport` establish the
source-context change needed for administrative choice binders. The proofs cover every finite
source fuel, source loops, embeddings, simultaneous gadget arguments, partial placement maps,
and matching expansion errors. They transport the same sparse replay outputs, including exact
preparation species and delivery bands. `RecursiveContextTransport` carries the generated
recursive histories through the same environment change. `RecursiveRecordChoice` constructs
the selected arm's exact extension and contributes no writes for the unselected arm. These
transport results support choice recursion; they do not by themselves install recursive
embedding or gadget compilation in the dispatcher.

Actual example `checked_choice_record_context.qppm` prepares T in the true arm and Y+ in
the false arm, runs a retained n+1-trip strided measurement loop in either arm, then consumes
its first writer. The continuation reads an imported record and freshly prepares T before its
final measurement. OCaml reserves LogicalAncilla[0,1), [1,2), and [2,3) for the two arms and
continuation. This keeps reserved allocation bands separate from branch-active preparations.
The actual export exposed a symbolic spelling mismatch: a selected lower bound was x+4-2 in
Lean and x+2 in OCaml. `RecordBandNormalization` now proves this cancellation under an adequate
literal offset. Insufficient offsets retain natural subtraction. A normalized selector receipt
preserves the exact record lookup, and both recursive frame and guard lowering use it.

`GeneratedChoiceRecordContext.certified` proves generated replay, final recursive histories and
sufficient-budget emitted decoding for every natural n and source fuel. Its normalized emitted
program text agrees with the actual symbolic QEC body, with explicit skip lines removed.
Independent actual-target replay checks n=0,1,3. Lean rejects a wrong imported selector,
misdelivered T, misdelivered Y+, an escaped optional writer and missing merged declarations;
an inactive-arm mutation leaves the selected execution accepted. The OCaml regression checks
both arm selectors, the imported selector and all three delivery bands, and refuses use of a
branch-only preparation without fresh continuation preparation. It includes seven source
refusals and the earlier natural-bound corner cases.

This closes parameter-choice recursion and return in the record-context dispatcher. M5 still
needs the same context threaded through general recursive loop bodies, embeddings and gadget
interfaces. In particular, the loop/program entry proofs currently specialize the source
context to `CheckedExecution.sourceContext env`; recursive embedding needs a justified source
placement change and caller restoration through those entry proofs. General OCaml/parser/emitter
correspondence and the whole-file quantum endpoint remain open. M5-M8 are not complete. Printed
artifact agreement is not injectivity of printing on internal origin annotations, and finite
actual-target checks do not replace uniform producer coverage.

Validation: all 52 new Lean proof gates pass with standard axioms. The choice example build
passes (4025 jobs). The broader integration passes (4238 jobs), including prior generated
contexts, substituted/nested selectors, retained-loop continuations, guarded-loop quantum
checks, artifact mutations and port return. The full OCaml `opam exec -- dune runtest --force` suite passes. The corpus checks 31 inputs, with 26
identical positive artifacts, five preserved negative controls and zero writes. Fresh choice,
guarded and sequential-consumer exports match all six saved Lean/QEC artifacts byte-for-byte.
Twelve affected handwritten Lean modules pass width, UTF-8 and proof-escape checks. The review
script parses and includes the choice fixture in fresh export, regeneration, hash and proof
checks; its proof module is also imported by the root. Logs: `compiler/_scratch/m5-choice-*`.
The whole-repository build and full review script were not run. No staging, commit or push was
performed.


### M5 progress: recursive embeddings preserve loop placement and histories (2026-09-11)

`RecordContextLowering.lower` now handles embeddings recursively through retained loops,
record consumers, runtime guards, parameter choices and sequences. Its correctness induction
preserves the caller's source context separately from the target environment. Embedding changes
source placement and the compilation base, then restores the caller placement on return; it does
not shift virtual ancilla addresses or discard the returned record history. The new
`correct_histories_context`, `correct_context` and `certifies_context` endpoints construct the
same canonical replay and emitted decoding from accepted lowering and the initial contracts.
Existing public theorem signatures remain available as specializations of the general proofs.

The required loop-entry correction is now proved through the full existing retained-loop path.
`LoopSourceContext` binds only the loop scalar while preserving the source placement map.
Generalized binder entry/reentry, effect-masked iterations, record/port history construction,
caller return, accepted loop lowering and program composition use that context. The original
proof bodies now specialize these general proofs, avoiding two independent implementations.
The choice induction also keeps the source context fixed while transporting the target's
administrative binder environment; its former source-context reconstruction is unnecessary.
Allocation readiness, lexical hygiene and exact record histories are still derived by the
accepted lowering path, with no supplied per-iteration histories.

Actual `checked_embedded_record_context.qppm` nests shifts by off and 1, prepares T, retains
an n+1-trip loop measuring data together with the ancilla, then consumes its first strided
record. Inner, enclosing and root consumers address data at off+1, off and 0. A final
measurement uses the original ancilla address after both returns. The OCaml regression checks
those exact symbolic placements and the unchanged ancilla. Lean proves the generated
certificate for every n, off and source fuel, and normalized emitted-program agreement with
the actual QEC. Independent actual-target replay checks (n,off)=(0,0),(1,3),(3,7), and rejects
loss of inner placement, loss of caller restoration and missing merged declarations.

This closes embedding placement and return in the recursive record dispatcher. It does not
close general recursive loop-body compilation: the retained-loop producer still invokes the
older body dispatcher, so recursive record import masking/reentry and nested loop construction
must be installed there. Head-first and descending loop constructors also still fall through
to the unsupported-leaf path in this dispatcher; their separate earlier proofs do not establish
common-dispatch coverage. Gadget interfaces, sufficient-check coverage, uniform production
OCaml/parser/emitter correspondence and whole-file quantum composition remain open. M5-M8
are not complete. Normalized printed-program agreement remains separate from a general
parser/renderer correspondence theorem.

Validation: all 39 new proof gates pass with standard axioms. The new embedded example passes
its 4026-job build; the broader integration passes all 4241 jobs, including earlier choice,
guard, loop, indexed-record, quantum and artifact controls. The full OCaml suite passes, including the
extended embedding regression and prior choice/guard controls. The corpus checks 31 inputs:
26 identical positive artifacts, five preserved negative controls, zero writes. Fresh embedded,
choice and guarded exports match all six saved Lean/QEC artifacts byte-for-byte. Fourteen
affected handwritten Lean files pass width, UTF-8 and proof-escape checks. The fixture is
registered in review regeneration/hash checks, and its proof is imported by the root and review.
Logs: `compiler/_scratch/m5-loop-source-*`, `m5-recursive-embedding.log`, and
`m5-embedded-*`. The whole-repository build and complete review script were not run. No staging,
commit or push was performed.

### M5 progress: recursive loop body producer and generated iteration histories (2026-09-11)

`RecursiveRecordMask` preserves range, optional, sequence and relocation structure when masking
imports by inferred source effects. Its reentry proof uses the actual cursor's record map.
`RecursiveRecordBinderContext` proves transport under checked binder independence, including
inner binders that shadow the changed name. Bounds remain in the enclosing scope. The masking
check is currently register-wide, matching the existing source-effect analysis; this is a
sound sufficient check, not complete index-sensitive preservation.

`RecordContextLoopReentry.correct` now applies those facts to accepted `RecordContextLowering`
receipts. It derives the source preservation facts from replay, restores the masked core and
recursive imports, and retains exact new-write extensions. `step` transports that context to
the next iteration. `RecordContextLoopExecution.histories` constructs every iteration cursor
and predecessor history by induction. `range_records` composes the exact recursive suffix,
including nested families and skipped optional writes. Source replay and retained target-loop
decoding are proved against the same body receipt.

`RecordContextLoopLowering.lower` performs both probe and positioned body lowering through the
recursive record dispatcher. It generates checked physical/record/syndrome/logical pitches,
checks binder independence and hygiene, and derives initial allocation readiness and every
iteration's resource ordering and lexical ranges. `Result.certifies` produces canonical replay,
returned recursive record tracking and sufficient-budget emitted decoding. No iteration
cursor, branch history, semantic condition plan or resource-ordering witness is a theorem input.
Initial caller context, allocation readiness, records and name freshness remain contracts.

Actual `checked_recursive_loop_body.qppm` retains an n-trip outer loop containing a two-trip
inner measurement loop followed by a consumer of its first strided writer. The generated
pitches are physical 6 and record 4 per outer iteration, with no logical or syndrome growth.
`GeneratedRecursiveLoopBody.certified` holds for every natural n and source fuel. The emitted
surface agrees with the actual OCaml QEC after removing skip lines; the actual declared code
is also equated to the theorem's code. Independent replay of the actual target passes at
n=0,1,3, and rejects a consumer changed to the previous iteration's record band. Missing merged
declarations are refused. The OCaml regression checks that both loops remain and the consumer
uses `[4*i,4*i+2)` at the correct producer depth.

This is a checked loop producer, not completion of common recursive dispatch. The existing
`RecordContextLowering.lower` still rejects this complete outer loop, while the new producer
accepts its recursive body. To install it as a range constructor, the next step must construct
the complete returned core and active-port context, then use that return in the recursive
correctness induction. The older `ScopedLoopFamilyOrigins` return relies on a scalar body
prefix and cannot simply be asserted for the new nested family histories. Exact recursive
records are now available; the core/port bridge and arbitrary nesting remain to be discharged.
Head-first/descending loops, gadget interfaces, sufficient-check coverage, uniform OCaml and
parser/emitter correspondence, and whole-file quantum composition remain open. M5–M8 are open.

Validation: 38 new proof gates pass with standard axioms and no proof escapes. The example
build passes (4031 jobs); the final integration passes (4058 jobs), including earlier generated
loop/guard/choice/embedding contexts, nested selectors, substitution and artifact controls.
The full OCaml suite and extended recursive-record regression pass. The corpus has 31 inputs:
26 byte-identical positive artifacts and five preserved negative controls, with zero writes.
Fresh exports of fixtures 25 and 26 match all four saved Lean/QEC files. The audit used the
built corpus/export executables after the shared Dune lock delayed a second invocation;
only this task's waiting invocation was stopped. Six handwritten Lean files pass width,
UTF-8 and proof-escape checks. The review script parses and registers fixture 26 for fresh
exports, regeneration, hash checks and proof builds; the root imports its proof module.
The whole-repository build and complete review script were not run. Logs are under
`compiler/_scratch/m5-recursive-loop-*`, `m5-record-context-*` and `m5-generated-recursive-loop-body.log`.
No staging, commit or push was performed.

### M5 progress: exact loop caller return and continued record compilation (2026-09-11)

`ScopedLoopPortHistory` constructs the exact accumulated active-port writes across retained
iterations, packages their barriers at the caller depth, and preserves zero-trip identity.
`ScopedProgramPorts` proves the property for the older retained-loop dispatcher, and
`RecordContextPorts.of_replay` derives it for recursive record bodies against their actual
canonical replay. These are generated histories, not supplied predecessor assumptions.

`RecordContextLoopReturn.correct` now returns the complete caller invariant, resource floors,
recursive record histories, and actual port history. `ready` retains the full static logical
allocation envelope, including slots whose preparation was skipped. Nested records remain in
the recursive summary; the returned flat cache is empty. This avoids asserting a false scalar
projection or treating reserved allocation bands as active prepared ports.

`RecordContextProgram.lower` installs the new loop return in a sequence/range dispatcher.
Its `correct_histories_context` constructs predecessor record extensions and exact port
histories; `correct_context` derives tracking; `certifies_context` constructs canonical replay
acceptance, the returned contexts/readiness, and sufficient-budget emitted decoding. Resource
ordering and the structural port prefix are also proved. The earlier public signatures are
preserved. The range body's two lowering passes still use `RecordContextLowering`: arbitrary
recursive closure through this new dispatcher is NOT yet proved or implemented.

Actual source `checked_recursive_loop_return.qppm` exposed an OCaml coverage gap: a nested
loop writer could be read inside its outer loop but not after the outer return. `lift_exports`
now specializes the final outer iteration when the outer range is provably nonempty and the
WHOLE source-write footprint is binder-independent and unconditional. It preserves the inner
binder and specializes only the outer record offset. Optional, varying-footprint, possibly
empty and unsupported descending cases retain conservative checks. This also handles repeated
constant source slots, including nonzero lower bounds. The earlier constant-slot negative
control now uses a possibly empty range; the accepted nonempty case has exact-band checks.
The complete fixture retains both loops, returns c[1] from cRec[4*n,4*n+2), and then measures
the magic port prepared before the loop.

`GeneratedRecursiveLoopReturn.certified` proves generated source replay and recursive record
tracking for every natural n and source fuel, plus generated emitted decoding for sufficient
target budgets. The full fixture lowers automatically through `RecordContextProgram.lower`.
The declared code is identified, source/target texts are associated, and emitted surface lines
match the OCaml artifact. Independent actual-target replay passes n=0 and n=1 and rejects five
mutations: stale first-iteration records, missing magic delivery, wrong magic state, omitted
merge |+> preparation, and missing merged declarations. The surface equality and finite target
checks do not replace the remaining uniform raw-file/parser/emitter correspondence proof.

Validation: all 36 new proof gates pass with standard axioms only. The final integration build
passes (4042 jobs), including existing loop-body, choice and embedding fixtures. The full OCaml
suite passes after the compiler change. Its recursive-record test now covers nested caller
returns, nonzero-lower-bound constant writes, ten refusals and natural bound controls. The actual
Examples corpus retains 26 byte-identical positive outputs and five untouched negative controls
(31 inputs; zero writes). Fresh exports of fixtures 26 and 27 match all four saved Lean/QEC files.
Six handwritten modules pass UTF-8, width and proof-escape checks. Fixture 27 is registered in
the root import and review script's fresh export, regeneration, hash and build steps; that script
parses. The isolated OCaml build directory is ignored. No whole-repository build, full review
script, staging, commit or push was performed. Logs: `compiler/_scratch/m5-return-*`,
`m5-record-context-program.log`, and `m5-generated-recursive-loop-return.log`.

M5 remains open. Next integrate the same recursive body receipt into loop entry/iteration/return
instead of calling the earlier body dispatcher, and then use the same contract under guards,
choices and embeddings. That integration must account for flat-cache erasure at joins, not
reuse scalar-prefix assumptions. Head-first/descending loop and gadget-interface obligations
and sufficient-check coverage remain. M6's production/raw-file correspondence, M7's finite
acceptance/cleanup, and M8's final audit also remain open. This checkpoint closes the caller
core/active-port return bridge and continuation composition, not the entire milestone.

### M5 progress: one recursive dispatcher across loops and control joins (2026-09-11)

The arbitrary-loop-depth dispatcher gap is closed for the admitted call-free fragment.
`RecordCompilerCertificate.Receipt` carries an executable tree/budget and erased proofs of
resource ordering, allocation readiness, exact predecessor record extensions, actual port
histories, source replay, and emitted decoding. It does not require flat record-prefix growth.
`ofProgram` derives this interface from established receipts, retaining their public APIs.
`RecordCompilerIteration` lifts this interface through body reentry and every iteration.
`RecordCompilerLoop.lower` accepts a recursive body compiler for BOTH probe and positioned
passes, checks its pitches/binders/admission, and constructs a complete returned receipt.
No iteration histories, caller-return witnesses or decoding derivations are new user inputs.

`RecursiveRecordCompiler.lower` now recursively handles sequences, ascending and head-first
loops, runtime guards, parameter choices, and embeddings. A loop body no longer drops back to
the older dispatcher. Guard and choice joins in `RecordCompilerControl` and
`RecordCompilerChoice` erase the redundant flat cache on return while preserving exact recursive
histories and the whole reserved allocation envelope. Their port histories distinguish executed
preparations from skipped guards and unselected arms. Head-first source expansion is proved to
have the same order as ascending expansion, rather than assuming equal trip sets suffice.

Actual fixture 28 contains three retained loop levels and consumes a nested writer at every
return; selectors use the correct producer depth and final iteration. Actual fixture 29 nests
loops under an embedding, parameter choice and runtime guard, includes a head-first loop,
uses an imported record after the joins, and delivers a fresh magic port beyond both arms'
reservations. Both whole sources lower automatically through the shared dispatcher.
`GeneratedRecursiveDispatch.certified` and `GeneratedRecursiveJoins.certified` hold for every
natural n and source fuel, with sufficient-budget generated target decoding. Their declared
code and associated texts are checked; generated surface lines match the actual OCaml output.
Actual-target checks at n=0,1 and negative mutations cover stale records, missing/wrong magic,
missing merge preparation/declarations, reused guarded/unselected ports, and escaped guarded
records. These finite actual-target checks are not a replacement for M6's uniform byte-level
parser/emitter connection or the final quantum endpoint.

Remaining M5 work is now isolated as follows (not additional milestones):
- Descending loops: construct receipts that follow decreasing source indices while allocation
  counters increase, preserve reverse execution order, and return exact records/ports/resources.
  The current ascending reentry theorem must not be applied to the clamped final descending
  binder without a separate exit argument.
- Gadget calls: link generated callee receipts to actual formals, placement/resource frames,
  returned recursive records/ports, and emitted retained calls. The present receipt's decoding
  contract is independent of the target gadget environment and holds at any call fuel; it is
  deliberately a call-free contract. Calls need a linked environment and sufficient source/target
  fuel, including justified recursive-call bounds, rather than silently reusing that contract.
- Admission coverage: check these constructors and their explicit preconditions against the
  intended program forms and parameter environments. Sound successful receipts do not establish
  that every intended source is admitted. M6–M8 remain open under their original scope.

Validation: all 56 new proof gates are confirmed in the final integration log and use standard
axioms only. The final integration build passes (4050 jobs), including existing caller-return,
choice and embedding regressions. The corpus has 26 byte-identical positive outputs and five
untouched negative controls (31 inputs; zero writes). The full OCaml suite passes, including a new
regression for three levels of returned writers, six retained choice loops, distinct delivery
bands and two escape refusals. The mutation harness normalizes CRLF before removing a source
line; a diagnostic run confirmed that the actual omitted delivery is refused. Fresh exports
of fixtures 28 and 29 match their four saved Lean/QEC files. Eight handwritten modules pass
width, UTF-8 and proof-escape checks. Both fixtures are registered in root imports and the review
script's fresh export, regeneration, hash and proof steps. Logs are under
`compiler/_scratch/m5-compiler-*`, `m5-recursive-*` and `m5-dispatch-*`. No legacy theorem API was
deleted, no whole-repository build/full review script was run, and no commit or push was made.


### M5 progress: descending source replay and a separate resource exit (2026-09-11)

The descending source-iteration and resource-ordering subgap is closed. It does not yet close
M5. `BoundedDescendingSlot.generate` checks a body's actual emitted cursor increment against
its certified bound and reverse-index layout. The body uses source index `hi - 1 - i` at
resource position `initial + i * pitch`. Its `step` applies only when another trip exists;
`finish` advances to the separately defined `initial + hi * pitch` exit. `exit_zero` covers
empty loops. `clamped_terminal` proves that substituting the clamped terminal source binder
falls strictly short of the exit for positive count and pitch. No terminal reentry is assumed.
`ScopedDescendingBudget` derives these results in all four resource namespaces.

`RecordCompilerSchedule.through` constructs histories along an arbitrary binder schedule;
`complete` reenters only between real trips and executes the last body directly. The two
new schedule drafts were consolidated into one module before final integration. Existing
public theorem APIs remain unchanged. `RecordCompilerDescending.lower` calls the recursive
body compiler for both sizing and positioned passes, then checks budgets, binder freedom,
allocation admission and scope hygiene. Initial contexts, allocation readiness and lexical
conditions are derived from this result, rather than supplied for every iteration.

`RecordCompilerDescendingExecution.histories` proves replay of the actual `forRangeDown`
source expansion, including reversed execution order, arbitrary trip count and zero trips.
It derives every predecessor record execution and active-port branch history from the body
receipt. `certifies` constructs canonical sparse-producer acceptance and bounds the final
logical reservation, used records and all imported resource frontiers by the separate exit.
The proof remains polymorphic in the code and recursive body receipt; it is not a surface-code
or concrete-trip enumeration argument.

Actual fixture 30 prepares T states at descending source indices, measures those ports,
uses the results for conditional frames, and prepares/measures a fresh continuation port.
`GeneratedDescendingResources.certified` instantiates the generated descending-loop replay
and resource-exit theorem for every natural n and source fuel. The source body is extracted
from the actual exported source AST. Raw source/target associations and the declared code are
checked. Independent whole-file target checks pass n=0,1,2,3 and reject seven mutations:
ascending source order, doubled singleton trips, missing magic, missing merge |+> preparation,
reused continuation delivery, stale record selection and missing merged declarations.
These finite actual-file checks do not establish uniform emitted-file correspondence.

The OCaml regression executes the actual fixture at n=0..6 and code distances 1 and 3. It
checks source order, final-round record selectors, ascending physical/logical/syndrome bands,
continuation allocation and two source refusals. The distance-3 control has nonzero syndrome
storage. An initial test expectation used the entire repeated measurement band; it was
corrected to the final round's two-bit selector, which is the compiler's intended semantics.
No production compiler bug or production compiler edit resulted from this checkpoint.

Remaining descending integration: package exact reversed record histories and active ports
into the caller's returned summary/context; prove the emitted ascending counter plus singleton
source-binder syntax implements the generated tree; install that complete receipt in
`RecursiveRecordCompiler.lower`. This is not yet done. Linked gadget environments, adequate
source/target call fuel and admission coverage remain under M5. M6–M8 retain their prior scope.
The existing call-free receipt must not be extended by assuming arbitrary target environments
or zero source call fuel can execute retained gadget calls.

Validation: all 46 new proof gates are confirmed in the final integration log and use standard
axioms only. The integration build passes (4051 jobs), including the existing recursive-dispatch
and control-join fixtures. The full OCaml suite passed. Corpus regeneration in check mode compiled 31 inputs with 26 byte-identical positive
outputs, five preserved negative controls and zero writes. Fresh fixture-30 exports match both
saved files byte for byte. Six handwritten modules pass width, UTF-8 and proof-escape checks.
The fixture is registered in the root import and review script's fresh export, regeneration,
hash and proof steps; the script parses. Logs are `compiler/_scratch/m5-descending-*`.
No whole-repository build/full review script, staging, commit or push was performed.


### M5 progress: descending caller histories and fixed-slot exports (2026-09-11)

The descending caller-return subgap is closed. `RecursiveRecordSubstitution` proves
capture-checked substitution of a complete recursive summary, including nested ranges,
retained families, optional writes and shifted record bands. `DescendingRecordSummary`
represents descending execution with an existing ascending range and reverse-index
substitution. Its certificate is generated by executable checks; exact histories preserve
iteration-before-statement write order. No new summary constructor or supplied history is used.

`RecordCompilerDescendingReturn.lower` wraps the accepted positioned body compiler and
constructs this history certificate. Its `correct` theorem derives a full caller sparse
invariant, all resource frontiers, predecessor record extensions and active-port branch
histories. The separate terminal resource envelope is retained; returning bindings does not
activate unused or untaken reserved slots. `ready` derives continuation allocation readiness.
The implementation is polymorphic in the code, caller state and recursive body receipt.

`GeneratedDescendingReturn.certified` composes the actual fixture-30 descending loop with its
parsed continuation for every natural n and source fuel. It constructs both compiler results
and all intermediate caller conditions. This is a source-replay theorem for the generated
tree, not yet a uniform theorem relating that tree to the actual emitted counter syntax.

The OCaml compiler previously refused every descending-loop record escape. `lift_exports` now
admits a provably nonempty descending loop when its entire fresh source-write footprint is
fixed and unconditional. It specializes the final source binder to zero and the allocation
counter to `hi - 1`, preserving inner binders and caller depth. Possibly empty loops, guarded
writes, varying slots, dependent inner bounds and other unsupported histories retain their
refusal barriers. Existing public theorem signatures are unchanged.

Actual fixture 31 prepares an imported T-state port, overwrites c[0] on descending data
indices, uses that record in a caller frame, then measures the imported port. The OCaml test
checks n=0..6 at distances 1 and 3, the final measurement round, multiple fixed writes,
nested/sibling loops, and overwritten/untouched imported records, plus five unsafe escape refusals. The full OCaml suite passes. Corpus check
regeneration compiles 31 inputs with 26 byte-identical positive outputs, five preserved
negative controls and zero writes. Fresh exports of fixtures 30 and 31 match all four saved
Lean/QEC artifacts.

The actual fixture exposed a text-association normalization gap: OCaml folds `(n + 1) - 1`
to `n`, while Lean's renderer retained the subtraction. `ArtifactSurface.foldIndex` now
cancels a trailing literal only when it is at least the subtracted literal, matching natural
monus semantics. The existing uniform correctness theorem retains its statement.

M5 remains open. The concrete remaining work is the emitted ascending counter/singleton
binder connection and installation of the resulting descending receipt in
`RecursiveRecordCompiler.lower`; a linked retained-gadget receipt with source/target fuel
conditions; and admission coverage under the original milestone scope. The current receipt
quantifies over arbitrary target gadget environments and all source fuel, so it cannot
soundly accept retained calls without a separate linked interface. M6–M8 retain their
original parser/emitter, whole-file quantum and final audit obligations.

Technical handoff for descending emitted syntax: target measurement actions store the full
parameter environment, including the fresh `rv_d*` counter. That environment is not equal,
even extensionally on every name, to the single-binder source environment. Do not try to
close the decoder with raw action equality or assume that adding a fresh binder preserves
all-name agreement. Establish agreement on the source's used names and transport replay,
then combine actual counter/singleton decoding and returned-context construction. Existing
`SourceScope.Agrees`, `hidden` and `QParamPPMAST.scalarNames` provide the relevant vocabulary;
`SourceContextTransport.Equivalent` currently requires agreement on all names.

`GeneratedDescendingCaller.certified` now proves complete source replay for actual fixture 31
for every natural n and source fuel. Prefix magic delivery, the descending return and the
record-reading continuation are all produced by the same existing recursive body compiler;
all intermediate contexts, allocation readiness and histories are derived. The emitted file's
source/target associations and declared code are checked independently. Whole-file replay at
n=0,1,2,3 passes, and five actual-target mutations are rejected: an earlier trip's record,
missing magic, missing plus preparation, wrong imported magic destination and missing merged
declaration. These finite emitted-file checks remain distinct from the uniform source theorem.

Validation: all 30 new proof gates pass in the final integration log, with standard axioms
only. The integration build completes successfully (4062 jobs), including the existing
recursive-dispatch, choice-join, capture/substitution and actual corpus text-association
regressions. Six handwritten modules pass width, UTF-8 and proof-escape scans. Fixtures 30
and 31 are registered in the root imports and review script's export, regeneration, hash and
proof steps; the script parses. Logs are `compiler/_scratch/m5-return-*` and
`compiler/_scratch/m5-reverse-*`. No whole-repository build or full review script was run;
no staging, commit or push was performed. M5 is not marked complete.


### M5 progress: common descending lowering and linked fuel (2026-09-15)

**The generic descending compiler-context, return, and emitted-counter derivation gap is closed
for the admitted call-free branch. M5 remains open.** The branch requires an empty source gadget
environment; no retained-call completeness is implied by this closure.

`SourceCounterContext`, `SourceCounterExpansion`, and `SourceCounterReplay` transport only the
source side across an unused generated counter. Target measurement actions retain their full
actual environments and raw protocols. `DescendingCounterSyntax.decoding` constructs the real
ascending counter/singleton-source-binder syntax; no raw AST equality is inferred from printed
arithmetic. Source freshness includes operands and binder names. The OCaml public entry point
already rejects reserved `rv_` names even when they occur free.

`LoopPairContext`, `RecordCompilerPairSchedule.complete`, and
`RecordCompilerCounterExecution.histories` construct per-trip contexts, cursor histories and
exact record extensions from body receipts. Both bindings change together, with one actual
resource comparison and no hypothetical terminal trip. `CounterRecordSummary.generate` checks
capture-safe source-binder substitution under the counter range and preserves exact last-writer
order. `CounterResourceSubstitution` and `ScopedCounterBudget` check the real increasing counter
positions through an equivalent decreasing-binder resource view, including natural subtraction,
empty loops and symbolic upper bounds. `PlacedPairAdmission` derives allocation readiness.

`RecordCompilerCounterLowering.lower` probes and sizes the body, constructs the second positioned
body receipt through the recursive compiler, and checks all static entry/lexical/resource/history
conditions. `RecordCompilerCounterReturn.certificate` derives the full caller context, exact
history extensions, active-port branches, resource return, and emitted decoding.
`RecursiveRecordCompiler.lower` now dispatches descending loops through this path. Both sizing
passes recurse through the same compiler, so nested admitted control does not require manual
per-example assembly. Existing public single-binder theorem signatures remain unchanged.

`GeneratedDescendingDispatch` uses a single compiler call on each actual exported source tree:
- Fixture 30: descending dynamic magic preparation, measurement, guarded frame and fresh caller
  preparation/measurement, including zero trips.
- Fixture 31: prefix T delivery, descending fixed-slot record overwrites, last-writer frame and
  measurement of an imported port.
- New fixture 32: an inner loop of length `i + 1` inside the descending loop, followed by fresh
  caller preparation. Unequal iteration costs leave unused reserved allocation slots.

Each example proves replay, returned record tracking and generated decoding for every natural n,
with independent source and target fuel. Their complete rendered bodies match the saved QEC.
`CheckedDescendingNested` separately checks fresh source/target text association and the declared
code, accepts actual QEC for n = 0, 1, 2, 3, and rejects reused counters, missing magic delivery,
missing plus preparation, and missing merge declarations. This does not replace M6's uniform
raw OCaml/parser-to-Lean correspondence or M7's whole-file quantum composition.

`SourceCallBudget.generate` now constructs sufficient source call depth by inspecting the actual
gadget table and all retained branches/bodies, without enumerating any loop trips. This check
covers statically bounded call graphs; parameter-decreasing recursion requires a separate
ranking/depth certificate. Its readiness
and interpreter stability theorems hold for every scalar/array/placement environment.
`GeneratedCallBudget` checks the actual two-deep CallReturn and parametric rotation-call fixtures,
plus zero-fuel call-free loops and missing/arity/depth/cyclic/guarded-error controls.
`SparseReplayFuel.replay` proves readiness from nonempty accepted replay, including runtime guards.
`LinkedRecordCompilerCertificate.Receipt` records an exact target gadget table and independent
source/target call depths and syntax budgets that depend on the parameter environment. A fixed
uniform depth would be too restrictive for the structural-recursion forms currently accepted by
`rules1.ml`; the interface now accommodates those forms without pretending to prove their
termination. Its endpoint lifts exact histories and decoding to sufficient fuel.
`LinkedRecordCompilerSequence` composes those receipts with maximum call depths and automatic
caller histories. `GeneratedLinkedDispatch` exercises the adapter on the complete nested program.

M5 has two remaining obligations:
1. Construct retained-call callee entry, rebased resources, recursive history/port return, and the
   actual emitted-call derivation through the linked interface; integrate these into the common
   walk, including loops with retained calls and ranking/depth certificates for accepted
   parameter-decreasing recursion. The environment-dependent interface, static source budget
   generator, stability and sequence proofs are now checked, but that constructor/integration
   is still missing.
2. Prove admission coverage for the milestone's supported symbolic forms. Sound sufficient
   arithmetic/scope checks alone do not establish completeness for all supported inputs.

M1–M4 remain complete; M6–M8 retain their parser/emitter, whole-file quantum and final audit scope.
No milestone status was changed. No OCaml production source changed in this checkpoint.

Validation: `compiler/_scratch/m5-counter-linked-final.log` records a successful 4087-job
focused integration build. All 133 new `#verify_clean` gates in 25 handwritten modules pass,
using standard Lean axioms only. The build also includes existing descending-return,
recursive-dispatch and choice-join regressions. The module audit found no proof escapes,
UTF-8/BOM, width, or trailing-whitespace problems. The review script parses and diff checks pass.
Fresh Lean and QEC exports for fixtures 30, 31 and 32 match all six saved files byte for byte.
Corpus regeneration in check mode compiled 31 inputs: 26 byte-identical positive outputs,
five preserved negative controls, zero writes. The new examples, fresh export comparison and
regeneration paths are registered in the root imports and review script. No whole-repository
build/full review script, staging, commit or push was performed in this checkpoint.


### M5 progress: ranked recursion and recursive call records (2026-09-15)

**M5 remains open.** This checkpoint closes the source-fuel obligation for checked guarded
self-recursion and the recursive record-return component. It does not claim a complete
retained-call compiler constructor, parser refinement, or whole-file quantum equivalence.

`RankedCallAdmission.generate` inspects the actual body of a resolved source gadget. The
admitted recursive calls pass the first formal minus one, occur on a proved positive-rank
branch, and preserve that formal through loop binders. Both recursive children and all
retained control bodies are checked. `RankedCallFuel` proves readiness by rank induction;
`RankedCallCertificate.generate` constructs the certificate from the actual gadget table.
Its sufficient call depth evaluates the first actual in the caller before installing formals.
Sibling calls and loop trips do not consume additional call depth. Larger source fuel
preserves expansion and interpretation in every other scalar, array and placement environment.
This covers the checked self-recursive form, not mutual recursion or every R1 recursion rule.

`RankedLookupCalls` applies that generator to `unaryQROMSegCoh` in the actual parsed
`Examples/Lookup/Lookup.qppm`. The example retains both recursive children and proves
readiness/stability uniformly in depth. Controls remove the rank guard, stop the decrement,
shadow the rank, and test insufficient versus zero depth. These are source expansion
obligations; no claim is made that they prove the Lookup QEC body or its resource recurrence.

`RecursiveCallReturn` generates a capture-safe simultaneous substitution certificate for
exactly `since before after`. It transports the recursive history, including nested ranges
and optional writes, retains imported caller records, and proves that a separate record-base
relocation is applied once to only the new writes. `LinkedCallRecordReturn.histories` derives
these extensions from the accepted linked body receipt instead of requesting histories or
per-trip writes as additional inputs.

`GeneratedCallRecordReturn` uses the actual inner preparation/measurement loop of fixture 32.
The common compiler constructs its body receipt; the return generator accepts `i := n` and
rejects the captured actual `i := j`. Its root theorem constructs source replay and caller
record extensions for every natural n and sufficient fuel. A generic root theorem prevents
repeated expansion of the large concrete compiler receipt. This regression covers the
actual inner body; the previous whole nested descending proof remains registered separately.

`TargetCallFrame.called` proves that adding any enclosing frame commutes with the actual QEC
call resolver, including refusal paths. All four resource namespaces compose independently;
actual arguments are still evaluated before formal bindings. `GeneratedCallFrames` uses the
actual emitted wrapper call and checks bases (3, 3, 0, 2), the scalar actual, arbitrary enclosing
frames, and malformed arity/family actuals. This is a context equality, not an identification
of differently framed raw protocols or a complete framed-body decoding theorem.

The exporter now has an optional `--source-only` mode for source-specific proofs on large
artifacts. It still runs R1, saves the actual QEC output, and embeds exact source/QEC text;
it omits only the unused Lean target-tree definition. Full export remains the default.
Combining it with `--certificate` is refused before any writes. `artifact_string_def` embeds
fresh UTF-8 text as a kernel string literal, avoiding deep character-list expressions; it
shares the existing file-read trust boundary and makes no parser/tree association claim.

Remaining M5 work, with the source-fuel/record components above removed from the to-do list:
1. Construct callee entry and caller return through the linked compiler interface, including
   simultaneous scalar scope, imported active ports, allocation origins, resource floors,
   and parameter-dependent footprint bounds for accepted recursive calls.
2. Construct framed protocol matching and full emitted-body/call derivations, with sufficient
   target syntax and call depths. The resolver frame law alone does not establish these.
3. Integrate those constructors into the common walk, including retained calls inside loops.
4. Prove admission coverage for the milestone's supported symbolic forms. A sound conservative
   check is not a completeness theorem for all supported OCaml outputs.

These refine the two previously recorded obligations; they do not add new milestone scope.
M1–M4 remain complete. M6–M8 retain parser/emitter correspondence, whole-file quantum
composition, and final audit. No milestone status has changed.

Validation: `compiler/_scratch/m5-ranked-final.log` records a successful 4089-job focused
integration build, including all 47 new proof gates in nine handwritten modules and existing
nested descending, recursive-join, static-call-budget and linked-dispatch regressions. Gates
use standard axioms only. The module audit finds no proof escapes, BOM, width, or trailing
whitespace issues; the updated review script parses. Fresh reduced Lookup Lean/QEC exports
match the saved pair byte for byte, and the QEC text matches the original full export.
The default export's seven existing artifact pairs are unchanged. Source-only selection tests
pass; contradictory certificate/source-only flags are refused without changing sentinel files.
Corpus check mode compiles 31 inputs: 26 byte-identical positives, five preserved negative
controls, zero writes. The new fixture and proofs are registered for root imports, fresh
export, optional regeneration, hash comparison and direct external-source rechecking.
Logs and audits use `compiler/_scratch/m5-ranked-*`, `m5-source-only-tests.log`, and
`m5-export-compatibility.log`. No whole-repository build/full review script, staging, commit
or push was performed. R1 lowering rules and source examples were not changed.


### M5 progress: framed surgery and complete target-body decoding (2026-09-15)

**M5 remains open.** The framing and emitted-body decoding components now have checked
constructors. They consume an existing local or linked compiler receipt; they do not yet
construct the retained-call compiler receipt from accepted lowering.

- `ResourceFrame` preserves independent resource namespaces, distinct parent count,
  logical-slot bounds and operand commutativity under arbitrary virtual call bases.
  `FramedProtocol` preserves the complete canonical protocol check, including its merged
  declaration, explicit plus preparation, extraction workspace and split yields.
- `FramedProtocolPrefix` retains earlier caller allocations unshifted, proves disjointness,
  transports the exact public outcome pair, and constructs the source measurement match.
  `ScopedCallResourceFrame` obtains its resource and record ceilings from the existing
  compiler cursor invariant. `SourceResourceFrame` transports independent source operands,
  including missing/invalid-port refusal, without changing scalar or placement contexts.
- `FramedTargetDerivation.construct` constructs complete decoding under arbitrary enclosing
  frames, including preparation, guards, loops and nested retained calls. The same syntax
  and call budgets suffice. It preserves each raw measurement protocol and decodes it under
  the composed context; no equality between differently framed raw syntax is assumed.
  `LinkedFramedDecoding` obtains that derivation from the linked receipt at its generated
  fuel bound and proves that larger budgets produce the same tree.
- `GeneratedFramedCalls` checks the complete actual call-return output for every parameter
  and frame, both nested calls, insufficient call fuel, and the source operands after the
  proved partial CCZ overwrite. `GeneratedFramedLoops` applies the constructor to the common
  compiler's complete nested descending-loop receipt, uniformly in parameters and fuel.
  `FramedSurgeryControls` checks the actual three-parent block and the custom [[4,2,2]]
  shared-parent example, whose extraction width depends on parameter aliasing. Controls
  reject missing plus preparation and overlapping caller allocations. A locally valid
  mutated merged-block name fails after framing when it aliases the logical family;
  this demonstrates why the existing namespace obligation must be retained.

Remaining M5 work, refining rather than expanding the previous checkpoint:
1. Construct retained-call entry/return from accepted lowering: simultaneous scalar scope,
   active ports, allocation origins, complete returned branch histories, and recursive
   footprint and target-depth bounds. The source-rank and recursive record-return components
   from the preceding checkpoint remain available.
2. Connect that constructor to the common walk, including retained calls in loops, and
   compose whole-body source replay with the generated framed target tree. Local measurement
   matching and full target decoding above do not establish dynamic preparation/history
   correspondence for an arbitrary callee body.
3. Prove admission coverage for the milestone's supported symbolic forms.

M1–M4 remain complete. M6–M8 still cover parser/emitter correspondence, whole-file quantum
composition and the final audit. No OCaml lowering rule, source example, or milestone status
was changed in this checkpoint. The three new example modules and compiler resource adapter
are registered in the root imports and repeatable example review.

Validation: `compiler/_scratch/m5-framed-final.log` records a successful 4100-job integration
build, including all 53 new proof gates in 11 handwritten modules, the preceding ranked-call
and recursive-record proofs, and the existing nested-loop regressions. All new gates use
standard Lean axioms only. `m5-framed-audit.json` records clean encoding, formatting and proof
escape checks. Fresh CallReturn and SharedParent exports match their saved artifacts byte
for byte. `m5-framed-corpus.log` records 31 compiled inputs: 26 identical positive outputs,
five preserved negative controls, zero writes. The updated review script parses. No full
repository build/full review script, staging, commit or push was performed.


### M5 progress: constructed callee entry and source-call histories (2026-09-15)

**M5 remains open.** The new `CallBodyConstruction.generate` endpoint runs the common body
compiler and constructs source-call replay. It no longer asks for a callee scalar/placement
scope, initial active-port history, callee record context, body replay, or returned branch
histories. `CallBodyReturn.generate` additionally constructs substitution and caller-visible
recursive record returns. `CallBodyPorts.scope` restores the caller's source context and
active-port scope from those same generated body histories.

The exact boundary matters: these are environment-indexed proof adapters for bodies accepted
by `RecursiveRecordCompiler.lower`. Their target is the generated, placed callee body. They
do not yet prove that the published retained-call instruction decodes to that generated tree,
produce the full caller compiler state with its allocation-origin ledger, or make the common
walk accept nested retained calls. No production call or loop has been inlined or unrolled.

- `CallConvention.resolved` derives the exact published QEC call entry for arbitrary scalar
  actuals and all five resource/data bases. It evaluates every actual in the caller, before
  installing any formal. Its data-base theorem prevents a same-named user formal from
  capturing the hidden data-base binding.
- `CallHiddenContext` transports source expansion and replay through any number of fresh
  administrative bindings, with arbitrary nonempty and recursive gadget tables. It covers
  both placement representations and preserves error paths, target environments and histories.
  `CallEntryContext` connects this result to actual source call lookup and simultaneous binding.
- `CallEntryAdmission` produces argument-lowering, arity, hidden-variable and generated-guard
  hygiene proofs from source syntax. Hidden-variable freshness covers every gadget body,
  including recursively reached callees. Callee guard-name freshness is derived from the
  caller's freshness. This is a sound entry checker, not M5's remaining admission-coverage proof.
- `CallEntryState` derives callee scalar/placement scope, reservation bounds, resource floors,
  and fresh compiler bookkeeping from the caller invariant. Caller active ports and records
  are retained. The four resource offsets are evaluated in the caller and frozen for this
  semantic proof, preventing parameter capture; this does not specialize emitted programs.
- `CallBodyConstruction.Result.histories` and `Result.certifies` invoke the common compiler
  receipt to derive complete body histories and independent source-call replay, uniformly in
  source fuel. Generated body decoding is included. The caller context and its initial
  validity/freshness remain the ordinary semantic entry contract.
- `CallBodyReturn.Returning.tracked` derives caller-visible recursive record summaries from
  accepted substitution over the actual compiled output. `CallBodyPorts.scope` transports
  the corresponding active-port writes through simultaneous substitution. Already placed
  new writes are not shifted twice, and earlier caller bindings keep their original frame.

`GeneratedCallEntry` uses the actual CallReturn source gadgets and compiles its actual caller
prefix to obtain entry invariants. It constructs the complete refresh-body replay for every
parameter and fuel, derives caller record/port returns, and checks the new c[1] outcome pair
(2,4) alongside the preserved c[0] pair (0,2). A concrete exact-output check includes the partial
CCZ overwrite. Negative controls cover hidden formals, a hidden read inside a nested callee,
generated guard-name capture, and wrong arity. Lookup tests the entry checker against its
actual recursive gadget table; this does not certify Lookup's full recursive body.

The remaining gates are concrete:
1. Construct the full returned compiler state, allocation origins and recursive resource
   bounds, then use the linked receipt interface to connect the original retained-call syntax
   to the generated body tree. The new scalar, entry, record and active-port components above
   are available; their assembly into this retained-call rule is still required.
2. Integrate that rule into the common recursive walk and retained loop rules. The executable
   `GeneratedCallEntry.nested_body_pending` check records the present boundary: `refresh`
   succeeds, while `wrapper` is still refused by this body constructor because it contains a
   retained call. That test must become a positive construction when this gate is closed.
3. Prove coverage for the milestone's supported symbolic forms, including recursive calls
   and loops. Per-environment accepted certificates and corpus tests do not prove coverage.

M1–M4 remain complete; M6–M8 remain separate parser/emitter, whole-file quantum composition,
and final-audit milestones. No OCaml lowering rules or source examples changed in this checkpoint.
Validation: `compiler/_scratch/m5-entry-final.log` records a successful 4106-job integration
build, including all 55 new proof gates in nine modules and the prior ranked-call, recursive
record-return, framed-protocol/body and nested-loop modules. All new gates use only standard
Lean axioms. `m5-entry-audit.json` records clean encoding, width, whitespace and proof-escape
checks; the temporary profiling commands were removed. A uniform `returned_summary` lemma
shares the computed summary, avoiding repeated normalization of the full generated receipt
inside the selector tests. The entry Boolean checker has an explicit equivalence theorem.
The final example module checks in the normal integration build.

Fresh OCaml CallReturn export is byte-identical to the saved artifact, including source and
QEC texts and their exported ASTs (`m5-entry-export.log`). Corpus check mode compiles 31 inputs:
26 unchanged positive artifacts, five preserved negative controls, zero writes
(`m5-entry-corpus.log`). The new example is registered in root imports and the repeatable review
script, whose parser check passes. No full-repository build/full review script, staging,
commit or push was performed.

### M5 progress: constructed caller state and continuation (2026-09-15)

M5 remains open. This checkpoint closes the accepted-body caller-state/resource-return
obligation from the preceding checkpoint, and uses that state to compile a real continuation.
It does not claim the retained nested-call dispatcher, admission coverage, M6, M7 or M8.

- `ScopedCallReturnState` is independent of the callee compiler. It returns symbolic ports
  by simultaneous substitution and rebasing, leaves imported caller origins unchanged, and
  reserves the complete callee allocation extent at the caller depth. Its readiness proof
  derives coverage, separation and room from caller/callee readiness. Its history proof changes
  the symbolic representation of actual writes without applying an extra address shift.
- `CallBodyStateReturn` constructs the full returned core and recursive record summary.
  The physical, record, syndrome and logical boundaries agree exactly with the callee's final
  placed boundaries. The caller's merged-block naming counter is preserved, matching OCaml's call rule.
  The old flat selector cache is cleared, while the recursive summary
  retains both imported and newly written records. The executable local-origin check supplies
  the export-depth condition; no returned cursor, port history or resource-return witness is
  supplied by the user. `Checked.certifies` packages replay acceptance, returned invariants,
  resource floors, recursive record tracking and complete callee-body decoding.
- `CallBodyContinuation.generate` immediately invokes `RecursiveRecordCompiler.lower` on the
  constructed return, starting the continuation's binder counter at the caller's counter plus
  one, as in OCaml. Its histories/certification endpoints compose the call replay with the
  continuation replay, including final resource readiness, records and active ports. Decoding
  still uses a callee context for the generated body and a caller context for the continuation;
  this is explicitly not a retained-call emitted-syntax derivation.
- `GeneratedCallContinuation` uses the parsed CallReturn prefix, actual refresh body and actual
  post-call continuation. Both record-dependent frames and the three-port measurement are
  accepted. The source replay and final invariants are proved for every natural i and every
  source fuel of the form fuel+1. Acceptance of the combined generator is proved separately
  from its compositional construction. Fixed-artifact checks compare the rendered continuation,
  and returned resource counters are checked for every i; these do not replace the uniform semantic theorem.
- `GeneratedGuardedCallReturn` is an explicitly modified version of the parsed refresh gadget,
  adding a conditional T delivery after its measurement. It checks the extra reservation,
  both outcome-dependent active ports, and a conservative refusal to resolve an ambiguously
  overwritten port. The unguarded version is the paired positive lookup control. This variant
  is a Lean regression, not an additional claim about a freshly emitted OCaml artifact.

The remaining M5 closure work is now explicit:

1. Construct a static linked receipt for retained calls from accepted callee lowering. Connect
   the already-proved argument/frame resolver, generated body derivation, caller return and
   sufficient call depths to the same emitted gadget table. The body adapter's frozen semantic
   offsets must not be mistaken for specialization of the parametric target syntax.
2. Install that retained-call rule in the recursive dispatcher, including calls inside loop
   bodies and the descending-counter path with nonempty source gadget environments. The
   actual `wrapper -> refresh` test is still a pending positive dispatcher gate.
3. Close the stated admission/coverage boundary for that common dispatcher, then connect it
   to the separately tracked parser/emitter and whole-file quantum milestones M6-M8.

Verification completed:

- `compiler/_scratch/m5-state-return-final.log`: the integration build passed all 4,111 jobs,
  including the preceding entry, frame, ranked-call and loop-return modules. All 34 new proof
  gates in five modules are accepted using only standard Lean axioms. The module list and
  per-file source hashes/gate audit are `m5-state-return-integration-modules.txt` and
  `m5-state-return-audit.json` in the same scratch directory. No proof escapes, debug commands,
  BOMs, over-width lines or trailing whitespace remain in the new Lean modules.
- The CallReturn OCaml export was regenerated into
  `compiler/_scratch/StateReturnCallReturnFixture.lean`; its complete AST/text export is
  byte-for-byte identical to the saved fixture (SHA-256
  `0bc7de63ecd0172eb19d4bd3c3e6119d659c6b70c544e0bb279f7b96dd55a925`).
  The production test also checks nested-call retention, both record selectors and the partial
  CCZ overwrite. See `m5-state-return-export.log`.
- `m5-state-return-corpus.log`: 31 examples compiled, all 26 positive artifacts unchanged,
  all five negative controls preserved, and no artifact writes.
- Both example modules are registered in `FormalRV.lean` and `scripts/ReviewQecExamples.ps1`;
  the review script parses. The full repository root build and full review script were not run.
  No OCaml lowering behavior or original source example changed in this checkpoint. No commit
  or push was performed.

Proof-engineering note: the combined generator's success is obtained with the general
`CallBodyContinuation.generate_some` lemma from its two generated success certificates.
Avoid re-expanding the complete dependent compiler result at every example proof. The fixed
rendered-continuation check is kernel-reduced separately from the uniform replay proof.
The final integration build contains no temporary profiling commands.

### M5 progress: actual retained-call replay linkage (2026-09-15)

M5 remains open. This checkpoint connects the actual CallReturn wrapper/refresh suffix to
compiler-generated replay and returned state, uniformly in i. It closes this emitted-syntax
example gate without changing the separate general dispatcher or admission boundary.

- `TargetReplayTransport` checks compatibility of independently decoded target spines.
  Measurements must agree on validation, grounded operands, the public outcome pair and
  allocated physical/syndrome/record windows. Other primitives retain their exact payload,
  including magic-state species, family and logical allocation band. Guards retain their
  selectors, recursively compatible bodies, and the reservation ceiling on the untaken branch.
  `check_sound` derives the relation from the finite check; `replay` transports canonical
  sparse derivations with exactly the same output cursors. This is replay compatibility, not
  an assertion that arbitrary physical circuits are identical.
- `GeneratedRetainedSourceLink.related` compares the original parsed wrapper call at depth two
  with the direct refresh call at depth one. It proves scalar/array/placement agreement through
  the duplicate forwarding bindings for every natural i.
- `GeneratedRetainedCallLink` independently decodes the actual emitted suffix, using the actual
  target gadget table. Its compatibility check connects that static retained-call syntax to
  the generated refresh body plus caller continuation for every i. Negative controls reject
  removal of explicit |+> helper preparation from the retained gadget table, replacement of
  the Y delivery by T, and insufficient target call fuel. These are modified Lean target
  controls; the original source and freshly exported OCaml artifact are unchanged.
- `GeneratedRetainedCallReplay.histories` derives actual retained-call replay and the final
  caller invariants, resource floors and recursive record tracking from the previous
  compiler-generated body/return/continuation proof. `certifies` proves independent replay
  producer acceptance and actual emitted decoding at every sufficient source fuel, target
  call fuel and syntax budget. No callee replay, returned address map, record history or
  actual-target matching witness is supplied as a theorem input.

Scope: the new endpoint starts at the proved caller-prefix cursor and covers the retained call
and complete post-call continuation. It is not a new whole-file quantum theorem, a general
compiler receipt for all environments/programs, or a proof that the old call-free body
constructor now accepts wrapper. `GeneratedCallEntry.nested_body_pending` remains correct.
M1-M4 remain complete, and M6-M8 remain separate open milestones.

Remaining M5 gates:
1. General static retained-call receipt construction from accepted callee lowering. The new
   transport checker supplies a checked linkage mechanism, but arbitrary parametric bodies
   still need a uniform construction/coverage proof for it.
2. Install that construction in the common recursive dispatcher, including calls within loops
   and the descending-counter path with nonempty gadget environments.
3. Prove admission/coverage for the supported symbolic forms in that common dispatcher.

Verification: `compiler/_scratch/m5-retained-link-final.log` records a successful 4,115-job
integration build, including the prior state-return, framed-call, ranked-call and loop-return
modules. All 14 new proof gates in four modules use only standard Lean axioms. The module list
and source-hash/style/proof-escape audit are `m5-retained-link-integration-modules.txt` and
`m5-retained-link-audit.json`. The three example modules are registered in root imports and
`scripts/ReviewQecExamples.ps1`, whose parser check passes. The full repository root build and
full review script were not run.

Fresh OCaml export `compiler/_scratch/RetainedLinkCallReturnFixture.lean` is byte-identical to
the saved fixture (SHA-256 0bc7de63ecd0172eb19d4bd3c3e6119d659c6b70c544e0bb279f7b96dd55a925).
`m5-retained-link-corpus.log` records 31 compiled examples: all 26 positive artifacts unchanged,
five preserved negative controls and zero writes. No OCaml lowering rules or original source
examples changed. No staging, commit or push was performed.

Proof-engineering note: normalizing the uniform compatibility check gives a constant true
function. Repeated elaborator unification of the full generated receipt is expensive. The two
reflected equality proofs therefore assign ordinary `Eq.refl true`/`Eq.refl false` terms and
let Lean's kernel check the complete definitional computations. Both pass `#verify_clean`;
this does not introduce an evaluation axiom. No temporary reduction/debug commands remain.

### M5 progress: static retained-call receipts and a proved interface repair (2026-09-15)

This checkpoint closes the environment-indexed callee/return obstacle and instantiates a complete
static linked receipt on the real CallReturn refresh gadget and parsed continuation. M5 is open.

**Interface defect, with a kernel counterexample.** `RetainedFamilyDomain.refused` proves that
the actual retained call is rejected at every syntax/call budget under a different data-family
name. `unrestricted_impossible` rules out any old `LinkedRecordCompilerCertificate.Receipt`
whose instructions are that call. Its unrestricted `decoded` field asked for more than the
QEC calling convention permits. This is a proof-interface defect, not a change to the language
or an observed compiler output bug. `DeclaredRecordCompilerCertificate.Receipt` explicitly
restricts the environment to the file's declared data family. Existing interfaces are preserved.

**Static construction.** `SymbolicCallEntry.values`, `windows`, `invariant` and `floors` interpret
administrative resource-base variables in the callee after simultaneous actual-argument binding.
`SymbolicCallBody.generate` compiles at those symbolic offsets once. `SymbolicCallReturn.generate`
then computes substituted recursive records, returned ports, the full reservation envelope and
all resource counters, without an environment argument. Its `histories` theorem derives the caller
return from the generated body. Guard reservation and branch-active port histories remain separate.
The symbolic placed body is used for replay; it is not emitted inside an additional call frame,
which would apply offsets twice.

**Actual emitted-call connection.** `DeclaredCallLink.generate` independently decodes the retained
call from the exact target gadget table and checks replay compatibility. `receipt` constructs the
static receipt after uniform acceptance of that executable gate. `TargetDerivationFuel.of_le`
preserves the exact decoded program and tree when increasing call fuel. Sequence composition uses
maximum source/target call depths and adds syntax budgets; caller histories and returned states
are composed automatically.

**Uniform example, without supplied link acceptance.** `GeneratedStaticCall.linked_declared`
proves that gate for every environment matching the file's data family, not only a chosen value
of i or empty prior-allocation lists. It compares the actual Y delivery and measurement, including
protocol validity, measured operands, decoded outcome pair and allocation/syndrome/record bands.
`GeneratedStaticReceipt.receipt` uses this theorem, then composes the common compiler's result for
the parsed continuation. `certifies` produces replay, allocation readiness, final caller invariants,
resource floors, recursive record tracking, active-port histories and exact retained-call decoding
for every i and all sufficient source/target fuel. The initial caller context and readiness are
derived from the actual parsed prefix as before; the theorem begins after that prefix. The source
call here is refresh. This does not replace the earlier separate proof of the original wrapper
suffix, nor claim a new whole-file OCaml/parser-to-quantum theorem.

**Remaining M5 obligations, not silently converted into preconditions.**

1. Derive uniform retained-call linkage admission for the general supported compiler-generated
   gadget table. The general `DeclaredCallLink.receipt` still takes that admission proof; the
   actual refresh example now supplies a theorem, but arbitrary gadgets do not yet have one.
2. Install the static call construction in the recursive compiler, including nested callee bodies
   and calls inside loops, guards, choices and embeddings, with sufficient per-iteration call-depth
   maxima. `SymbolicCallBody.generate` still delegates to `RecursiveRecordCompiler.lower`, whose
   body fallback is call-free; the descending branch still requires an empty source gadget table.
3. Close the remaining supported-form/admission coverage obligations on that integrated path.
   Existing call-free loop/history/context proofs remain checked. General production raw-byte
   correspondence and whole-file quantum composition remain later milestones.

Validation: all 40 new proof gates and the 4,125-job integration build passed; the ten new
modules have no proof escapes or temporary debug commands. Evidence is recorded in
`compiler/_scratch/m5-static-receipt-final.log` and `m5-static-receipt-audit.json`; the module list is `m5-static-receipt-integration-modules.txt`.
The fresh CallReturn export is byte-identical to the saved fixture, with SHA-256
`0bc7de63ecd0172eb19d4bd3c3e6119d659c6b70c544e0bb279f7b96dd55a925`.
The freshly regenerated corpus has 26 unchanged positive artifacts and five preserved negative
controls, with no refusals or rewritten outputs. Logs: `m5-static-receipt-export.log` and
`m5-static-receipt-corpus.log`. No OCaml behavior changed in this checkpoint.

### M5 progress: declared-family loop composition and an actual retained-call loop (2026-09-15)

This checkpoint closes composition of declared-family linked receipts through ascending loops,
head-first loops, guards and embeddings. M5 remains open; the general compiler is not yet proved
complete for every supported gadget/control combination.

**Generic construction.** `DeclaredRecordCompilerHistory` exposes sufficient-fuel histories and
port-history determinism. `DeclaredRecordCompilerIteration.histories` derives reentry, resource
floors, effects and records across all trips from the generated body receipt. Its `bound` is the
finite maximum of an arbitrary environment-dependent demand over the actual iteration environments.
The source and target call-depth bounds are separate from the syntax budget. `decoding` raises each
iteration's body budget and call fuel to these maxima and constructs the retained-loop derivation.
No supplied iteration replay, monotonicity assumption about tables, or fixed unrolling bound is used.

`DeclaredRecordCompilerLoop.lower` runs the body compiler at both probe and positioned states,
checks the existing sizing/hygiene/ledger admissions, and returns a static result. `certificate`
constructs complete caller histories, returned ports, records and independent target decoding.
`DeclaredRecordCompilerControl` carries these receipts through guards, embeddings and head-first
loops. Skipped guards reserve their resource envelope while retaining only branch-active ports.
Existing checked interfaces and compiler behavior are preserved.

**Actual OCaml evidence.** New `compiler/test/fixtures/translation/CallLoop.qppm` prepares a CCZ,
measures a caller record and then repeats the real refresh gadget in `for 0 <= j < n`. Every trip
prepares Y on the same public ancilla port and writes the same public record. The emitted call
uses physical base `3 + 3*j`, logical base `3 + j` and record base `2 + 2*j`; syntax remains a loop.
The fresh source/target export and associated QEC text are saved as `CallLoopFixture.lean/.qec`.

`GeneratedPlacedCall.linked_declared` proves actual-table linkage at every symbolic caller state
and relocation offset, for every environment with the declared data family, including arbitrary
prior allocation lists. It checks preparation species/family/band and measurement validity,
operands, outcomes and resource bands. This supplies the loop body's two compiler passes without
assuming acceptance. `GeneratedCallLoop.accepted` checks the complete loop admission;
`source_fuel`, `target_fuel` and `syntax_budget` prove that call depth one and syntax budget ten
suffice for every iteration count, including zero.

`GeneratedCallLoopContext` derives the initial caller assumptions from the actual parsed prefix
for all i and n. `GeneratedCallLoopReplay.certifies` then constructs replay, allocation readiness,
final caller invariants, resource floors, recursive record tracking, active-port histories and
retained-loop decoding for every i, n and sufficient source/target fuel. Its endpoint begins after
the prefix; it does not assert a new whole-file quantum or raw-parser correctness theorem.

**Emitted-syntax boundary.** `emitted_loop` checks the actual loop bounds and `rendered_body`
checks the exact printed retained call and all arguments against the compiled body instructions.
The generic Lean loop packer inserts a trailing skip, so whole-loop byte equality would be false.
The proof does not assume that equality. The uniform replay endpoint decodes the loop generated by
the Lean constructor; the actual whole-file target is independently checked at the zero-trip and
repeated-trip witnesses. These witness checks are not represented as a universal whole-file proof.

**Negative controls.** `GeneratedCallLoopMutations.original` accepts a faithful reconstruction of
the actual loop. `physical_reuse`, `logical_reuse` and `record_reuse` each prove rejection after
replacing just the corresponding hidden call base with zero. Thus the positive loop checks do not
succeed by ignoring its physical, logical-delivery or measurement-record offsets.

**Remaining M5 gates.**
1. Derive uniform linkage admission for general supported compiler-generated gadget tables;
   the general `DeclaredCallLink.receipt` still requires it. The refresh example discharges it.
2. Integrate static call construction into the common recursive dispatcher, including nested
   callee bodies, choices and descending loops with nonempty gadget environments. The declared
   loop/control composition theorems now exist, but `SymbolicCallBody.generate` still uses the
   old call-free body compiler. An example-specific body callback does not close this gate.
3. Prove supported-form/admission coverage for that integrated path. M1-M4 remain complete;
   production raw-byte correspondence and whole-file quantum composition remain later milestones.

Validation: all 47 proof gates in nine new proof modules pass, with only standard Lean axioms.
`compiler/_scratch/m5-declared-loop-final.log` records the successful 4,135-job integration build;
`m5-declared-loop-integration-modules.txt` and `m5-declared-loop-audit.json` record its module list,
source hashes, formatting checks and proof-escape scan. The generated data module is additional.
Root imports and `scripts/ReviewQecExamples.ps1` include the new checks. The review script now
regenerates and compares both CallLoop exports; its PowerShell parser check passes. The full root
build and full review script were not run.

Fresh independent export `m5-call-loop-fresh.log` is byte-identical for both saved outputs:
Lean SHA-256 `093b2c07295d9cf8a49585552cbebe5eefc2fb67fb0115b39cacefb388e5dca0`;
QEC SHA-256 `5aa70f2f522c3977e7467e03d2e8f00bda7fa49c4e5b788142c5e0179871ac19`.
`m5-declared-loop-corpus.log` records 26 unchanged positive examples and five preserved negative
controls: 31 compiled, no refusals and no rewritten outputs. No OCaml lowering rules changed.
No staging, commit or push was performed in this checkpoint.


### M5 progress: common declared dispatcher and full-source retained-call replay (2026-09-15)

This checkpoint integrates declared-family composition into one recursive compiler walk. It
removes the previous example-specific loop-body compiler from the full-source CallLoop proof.
M5 remains open: an explicit call-admission backend is still a compiler input, and the checked
example backend is specialized to one actual gadget/configuration.

**Common construction.** `DeclaredRecordCompilerChoice.certificate` constructs both arm
histories, resource reservations and emitted decoding, using separate source/target fuel maxima
at the actual arm environments. `DeclaredRecursiveRecordCompiler.lower` recursively handles
sequences, retained ascending/head-first loops, choices, guards and embeddings with the same
backend at every recursive call. `DeclaredCallBody.generate` and `returned` use this walk for
callee compilation and checked caller return, instead of forcing every callee through the old
call-free body compiler. `Receipt.atSerial` reuses a callee compiled in its own namespace.
These constructions preserve the existing checked receipt interfaces.

`ofZeroFuelReceipt` transports any successful old zero-fuel receipt to an arbitrary enclosing
source gadget table. Source expansion at zero fuel ignores that table definitionally; the
existing sufficient-fuel theorem then supplies replay at larger fuel. The common dispatcher's
descending branch uses this adapter. This removes the empty-table restriction for call-free
descending bodies, including nested descending loops. Actual calls inside descending bodies
remain unsupported by this branch; the adapter does not assert otherwise.

**Whole-source actual example.** `GeneratedCallBackend` packages the previously proved uniform
refresh linkage as an executable checked backend. It accepts arbitrary incoming states, symbolic
relocation offsets and name counters, but only the fixture configuration, call arguments,
identity placement and supported depth. This specialization is explicit and unsupported cases
return `none`. `callee_accepted` also checks the common callee constructor on the real refresh
body. It is not a general nested-callee admission theorem.

`GeneratedCallDispatch` compiles the actual parsed CallLoop source, including its prefix, in one
call starting from `CallEntryState.state`. `GeneratedCallDispatchReplay.certifies` proves replay,
allocation readiness, final caller invariants, resource floors, record tracking, active-port
histories and emitted decoding for every natural i and n. Source and target call depth one
suffice independently of the trip count. No prefix state or per-iteration body callback is
supplied to this endpoint. The two fuel proofs use ordinary elaborated proof terms checked by
the Lean kernel; there is no native-evaluation axiom or additional trust assumption.

`GeneratedCallDispatchSurface.emitted` compares the complete printed body against the actual
OCaml target after removing administrative skip lines. This is a precise rendered-syntax
connection, not byte identity, a universal parser theorem or a new whole-file quantum theorem.
`GeneratedDeclaredDescending` checks the actual nested descending source with the real, unused
CallLoop gadget table, retaining the same emitted instructions and zero source/target call fuel.

**Example-driven admission review.** `GeneratedCallDispatchControls` checks a parameter choice
around the actual retained-call loop and verifies that its source really contains a call. A
separate guarded-loop control is rejected: loop reentry masks the imported c[0] when the body
may write the c namespace. Production OCaml also refuses this case and the smaller read-only
c[0]/write-c[1] example with the explicit record-alias/loop-carried-overwrite diagnostic. New
`CallLoopGuard.qppm`, `ReadOnlyLoopGuard.qppm` and `call_loop_guard.ml` preserve both refusals.
This is conservative shared admission, not evidence of an accepted miscompiled QEC program.
The choice/guard Lean controls reuse actual parsed leaves but are structural variants, not
additional positive whole-file OCaml exports.

**Remaining M5 gates.**
1. Derive uniform linkage admission from general compiler-generated gadget tables, replacing the
   fixture-specialized backend. `DeclaredCallLink.receipt` still requires that admission proof.
2. Supply this backend through nested/ranked callee construction and calls in descending bodies;
   the common recursive/control machinery now exists, but its backend does not cover these forms.
3. Prove supported-form/admission coverage for the integrated path. General raw-parser/OCaml
   correspondence and whole-file quantum composition remain M6-M8 work. M1-M4 remain complete.

Validation: all 26 new proof gates in ten proof modules pass with only standard Lean axioms.
The final 4,145-job integration build succeeded (`compiler/_scratch/m5-dispatch-final2.log`).
`m5-dispatch-integration-modules.txt` and `m5-dispatch-audit.json` record the module list, source
hashes, formatting checks and reviewed proof-escape scan. Root imports and
`scripts/ReviewQecExamples.ps1` include the new examples; the review script also runs both new
OCaml refusal tests and passes its PowerShell parser check. The full root build and full review
script were not run. No OCaml lowering rules changed; no staging, commit or push was performed.

`m5-dispatch-corpus.log` records 26 unchanged positive artifacts and five preserved negative
controls (31 compiled, zero refused, zero updated). `m5-call-loop-guard.log` and
`m5-readonly-loop-guard.log` both pass. The fresh CallLoop export is byte-identical to both saved
files: Lean SHA-256 `093b2c07295d9cf8a49585552cbebe5eefc2fb67fb0115b39cacefb388e5dca0` and
QEC SHA-256 `5aa70f2f522c3977e7467e03d2e8f00bda7fa49c4e5b788142c5e0179871ac19`.
Export log: `m5-dispatch-export.log`.


### M5 progress: checked call signatures and complete target producers (2026-09-15)

This checkpoint removes separate declaration-resolution, target-producer-success and guessed
compatibility-depth obligations from the retained-call construction. M5 remains open: general
body correspondence, recursive-call integration and supported-form coverage are still required.

**Declaration admission.** `DeclaredCallSignature.generate` finds the actual target declaration
and checks its full ordered signature against source scalar formals, all five hidden resource
bases, the code name and both family names. `Certificate.resolves` derives actual QEC call
resolution for every caller environment with the declared data family, every arity-correct
argument list and every set of symbolic bases. `generate_complete` proves acceptance of every
signature satisfying that exact contract. Family widths are retained from the declaration;
this signature theorem does not prove their resource adequacy or the gadget body's semantics.

**Independent producer completeness.** `TargetDerivationComplete.accepted` proves that the
unchanged target producer accepts every compositional derivation at the same syntax/call
budgets. Its loop proof constructs all finite iteration results; its call case recursively
constructs the actual resolved body. `tree_eq` proves the independently produced tree equals
the derivation's tree. These are generic theorems, with no supplied decoder-success gate or
example-specific unrolling bound. They do not themselves construct the input body derivation.

`TargetReplayComplete` computes a compatibility-check budget from the decoded source-side
spine, counting both guard bodies and sequence tails. `check_iff` proves that this finite check
accepts exactly the existing replay relation. The relation preserves preparation species,
families and bands, measured operands, protocol validation, public outcomes, resource windows,
guard selectors and untaken reservation ceilings. The bound concerns the finite semantic
expansion used by validation; emitted loop and gadget syntax remains parametric.

**Retained-call construction.** `DeclaredCallConstruction.decoding` constructs a complete call
derivation from the admitted declaration and its body derivation, adding one syntax level and
one call level. `accepted` then derives independent target-producer acceptance and compatibility
checker acceptance using the computed budget. Its remaining inputs are explicit: a body
derivation under the resolved target frame and a replay relation to the symbolically relocated
source-body receipt. No new axiom, weakened protocol check or changed existing theorem signature
is introduced. Deriving these body inputs uniformly from accepted general lowering remains work.

**Actual examples.** `GeneratedCallSignature` accepts both actual exported refresh and wrapper
signatures, proves refresh resolution for arbitrary scalar actuals and bases, and rejects an
undeclared name, reordered scalars, wrong code/family, missing base and duplicated base.
`GeneratedCallProducer.accepted` derives independent decoding of the entire CallLoop reference
output for every i and n at its generated syntax budget and call depth one. `exact_tree` proves
that producer reconstructs exactly the compiler receipt's tree. The previously proved printed
connection to OCaml output still removes administrative skip lines; no universal parser or
whole-file quantum theorem is claimed here.

`GeneratedCallLinkConstruction.linked` exercises the new generic constructor on the actual
refresh declaration at every symbolic caller state and relocation offset. It decodes the real
callee body, reuses the existing refresh-specific body correspondence, and derives the retained
call admission with computed compatibility fuel. It does not generalize that body correspondence
to arbitrary gadgets or silently replace the general backend with a fixture-only proof.

**Remaining M5 gates.**
1. Prove the general callee-body/framing correspondence from compiler construction: the body
   compiled with symbolic administrative offsets must match the actual declared body decoded
   under its caller frame. Checked signature resolution and sufficient checking depth are now
   derived; this semantic body relation and its target derivation are not yet derived generally.
2. Install the resulting general backend for nested/ranked calls and calls in descending bodies.
   The common dispatcher and callee constructor already exist, but the accepted backend still
   specializes to the actual refresh example.
3. Prove supported-form/admission coverage for the integrated path. M6-M8 retain production
   parser/OCaml correspondence and whole-file quantum composition. M1-M4 remain complete.

Validation: all 25 new proof gates in seven modules pass with only standard Lean axioms.
The 4,152-job integration build succeeded (`compiler/_scratch/m5-call-admission-final.log`).
`m5-call-admission-modules.txt` and `m5-call-admission-audit.json` record the exact module set,
source hashes, formatting and proof-escape review. All three new example clients are registered
in the root and review script; the PowerShell parser check passes. The full root build and full
review script were not run. No OCaml lowering behavior changed; no staging, commit or push.

Fresh corpus review (`m5-call-admission-corpus.log`): 26 positive artifacts unchanged, five
negative controls preserved, 31 compiled, zero refused, zero updated. The newly exported actual
CallLoop Lean and QEC artifacts are byte-identical to the saved fixtures. SHA-256 values are
`093b2c07295d9cf8a49585552cbebe5eefc2fb67fb0115b39cacefb388e5dca0` (Lean) and
`5aa70f2f522c3977e7467e03d2e8f00bda7fa49c4e5b788142c5e0179871ac19` (QEC).
The export log is `m5-call-admission-export.log`.


### M5 progress: generic scoped-body framing (2026-09-15)

This checkpoint constructs framing correspondence for actual scoped compiler receipts covering
preparation, measurement, frame updates, symbolic rotation, conditional frames, sequences,
embeddings and runtime guards. These cases no longer require an independently supplied body
decoding or body compatibility proof. M5 remains open for the general declared-family path.

**Locality and call entry.** `CallLocalOperands.check` checks that logical-ancilla operands
belong to a scope strictly inside the relocation boundary. Compiler relocation uses this
lexical condition; the QEC call frame shifts every operand in the logical-ancilla family.
`CallFrameEntry.admitted` derives the frame from the actual simultaneous scalar/base binding
using the existing call-entry freshness proof. It does not assume a separate frame equality.

**All primitive cases.** `CallSurgeryCorrespondence.validity` proves equivalence of the full
unchanged protocol validation predicate for canonical surgery under symbolic relocation versus
concrete call framing. It is uniform in the code, operands, parameter environment, four offsets,
parent width, declarations and caller resource histories. `compatible` also preserves grounded
operands, final outcomes and all five resource windows. The conditions are local logical
operands and a merged-block name distinct from the logical-ancilla family. This is compatibility
of two representations, not an assertion that arbitrary code declarations or histories pass
validation. `CallAtomicCorrespondence` proves exact primitive decoding equality for explicit
T/CCZ/Y delivery, frames, conditional selectors and symbolic rotations.

**Compiler construction.** `ScopedLeafFraming.construct` consumes actual scoped leaf emission.
`ScopedSequenceFraming.construct` and `ScopedControlFraming.construct` induct on existing
compiler receipts and construct the complete framed derivation at the compiler's own budget.
Their finite checks inspect operand locality and selector origin depths. No quantum equality,
protocol-validation success, target-decoder success, guessed budget or action-by-action replay
relation is an input. Guard correspondence derives the untaken reservation ceiling from the
body relation. `ScopedControlFraming.accepted` then derives independent producer acceptance.
These are additional checked admission conditions; a universal proof that every supported
callee passes these locality checks has not yet been supplied.

**Example clients.** `GeneratedBodyFraming` recompiles the actual parsed CallLoop refresh body,
checks locality and matches its rendered instructions to the saved OCaml export. Generic
framing derives independent decoding under the actual call-entry context for every environment
and base tuple. The declared-call resolver still checks argument arity separately. A negative
regression erases the compiled operands' scope depths and proves that scoped relocation and
call framing then address different logical qubits. The printed language omits these depths;
this regression is not a claim that the saved output is invalid. It shows why rendered equality
alone cannot supply the missing semantic emitted-syntax connection. `GeneratedGuardFraming`
uses the actual nested-runtime-guard compiler receipt and preserves its reservation ceiling
for every environment and symbolic offset.

**Remaining M5 gates.**
1. Extend the scoped-body construction to the common declared-family compiler, including loops,
   parameter choices and nested/ranked calls. Connect its generated body to the independently
   decoded declaration, accounting for printed normalization and erased compiler metadata.
2. Install this general backend in callee construction and descending bodies, replacing the
   fixture-specific refresh backend. Checked call signatures and complete producer/checker
   budgets are already available; the general body integration remains necessary. Nested entry
   must relate cumulative symbolic bases to the separately composed runtime frame and its
   scalar bindings; `CallFrameEntry` currently proves entry from the zero enclosing frame.
3. Prove supported-form/admission coverage, including locality from accepted callee lowering.
   M1-M4 remain complete; M6-M8 retain production parser/OCaml correspondence and whole-file
   quantum composition. The endpoint and these boundaries have not been weakened.

Validation: all 38 new proof gates in nine modules pass with only standard Lean axioms.
The 4,168-job integration build passed (`compiler/_scratch/m5-framing-final.log`).
`m5-framing-modules.txt` lists the 84 integration targets; `m5-framing-audit.json` records
source hashes, each module's accepted gates, formatting and the proof-escape scan. Both new
example clients are registered in the root and review script; its PowerShell parser check
passes. The full root build and full review script were not run. No OCaml lowering behavior
changed; no staging, commit or push was performed.

The fresh corpus review (`m5-framing-corpus.log`) compiled 31 inputs: all 26 positive artifacts
are unchanged, five negative controls are preserved, zero inputs were refused, and zero files
were updated. The fresh CallLoop export is byte-identical to both saved artifacts:
Lean SHA-256 `093b2c07295d9cf8a49585552cbebe5eefc2fb67fb0115b39cacefb388e5dca0`;
QEC SHA-256 `5aa70f2f522c3977e7467e03d2e8f00bda7fa49c4e5b788142c5e0179871ac19`.
The export log is `m5-framing-export.log`.

### M5 progress: scoped callee construction and generic exact-declaration backend (2026-09-15)

This checkpoint closes scoped framing through parameter choices and retained ranges, then
constructs a generic retained-call receipt from that lowering. It also checks the whole actual
CallLoop source with this backend. M5 remains open: the positive target declaration retains
internal compiler metadata, and nested/descending callee coverage is still incomplete.

**Range and choice induction.** `CallRangeFraming.bound_context` proves that binding an iteration
variable preserves the captured frame when the compiler's offset-freedom check passes.
`construct` builds every iteration's decoding and replay relation from the uniform body
construction. `ScopedRecursiveFraming.construct` handles actual recursive lowering, including
both parameter-choice loops, ordinary and record-family guards, embeddings and sequences.
The untaken guard reservation follows from the existing ceiling-transport theorem.
`ScopedLoopFraming.construct` uses the accepted loop's actual second lowering and checked
offset-freedom certificate. It does not assume an iteration body proof or use the sizing probe
as the emitted body. `ScopedProgramFraming` extracts relative syntax, proves that relocation
recovers the exact compiler output, and constructs framed decoding at its derived budget.

**Generic callee backend.** `ScopedCallTemplate.generate` checks source entry, actual scoped
lowering, finite locality/binder checks, the actual target declaration signature and equality
of its body spine with the generated relative instructions. `Certificate.compiled` constructs
the full compiler receipt, including histories, from the lowering. `Certificate.linked` derives
independent target-producer and compatibility-check success under simultaneous call binding.
The body derivation, compatibility relation and numerical checker budgets are no longer theorem
inputs on this path. `compiledAt` preserves this construction at an arbitrary caller counter.

`ScopedCallBackend.calls` is an implementation of the common declared compiler's backend
interface. It compiles each callee in its own name namespace starting at zero, reindexes the
receipt to the caller counter, checks record return and local ports, and constructs the call
receipt. It has no fixed gadget name, argument tuple or caller counter. Its static proof
parameter is the data-family naming convention; it accepts that family and identity placement.
It still requires the scoped callee compiler and exact declaration match to succeed.

**Actual examples and limits.** `GeneratedProgramFraming` checks the complete parsed
loop-and-choice continuation and all three nested-choice variants (plain, guarded, embedded).
Generic framing yields independent decoding and source replay with the same returned cursors;
the continuation proof is uniform in trip count and source fuel, and the choices are uniform
in environments and source fuel subject to existing initial name freshness.

`GeneratedTemplateCall` lowers the actual parsed refresh source, constructs a declaration
retaining its internal scope metadata, and checks that it prints identically to the saved
OCaml declaration. The generic backend accepts arbitrary caller positions and counters, and
the link theorem holds for every environment declaring the chosen data family. A negative
control proves that the raw exported declaration is refused by this exact-syntax gate.
This refusal is not a claim that the QEC text is semantically incorrect; its missing metadata
cannot be silently supplied by equality of rendered text.

`GeneratedTemplateDispatch` uses this generic backend in the common compiler for the entire
parsed CallLoop source. It proves compilation acceptance, equality of the printed program
(ignoring administrative skips), source replay from the empty context for every `i` and `n`
at the derived source fuel, and independent emitted decoding at the derived target budgets.
The declaration with retained metadata is explicitly the target of this theorem. The earlier
fixture-specific backend and its raw-export theorem remain separate regression endpoints.

**Remaining M5 gates, without changing the finish line.**
1. Connect general raw exported declarations to the generated relative bodies, accounting for
   arithmetic normalization, omitted scope depths and canonical protocol shape. Printed
   equality alone is insufficient. The exact-declaration backend is checked but does not
   discharge this broader syntax obligation.
2. Extend callee construction beyond scoped bodies to the common declared-family receipts,
   including nested/ranked calls and calls inside descending bodies. Nested call entry must
   relate cumulative symbolic bases, scalar rebinding and the composed runtime frame;
   `CallFrameEntry` still establishes entry from the zero enclosing frame.
3. Prove supported-form/admission coverage, including the new finite locality checks, and
   install the general backend across the intended production-facing paths. The complete
   CallLoop client is regression evidence, not universal coverage.
M1-M4 remain complete; M6-M8 retain the production OCaml/parser association and whole-file
quantum composition obligations documented above.

Validation: all 33 new proof gates in nine modules pass with only standard Lean axioms.
The 93-target integration build passed in 4,331 jobs
(`compiler/_scratch/m5-scoped-template-final.log`). The module list and source-hash/proof/format
audit are `m5-scoped-template-modules.txt` and `m5-scoped-template-audit.json`. The three new
example clients are registered in the root and review script. The full root and full review
script were not run. No OCaml behavior changed and no staging, commit or push was performed.

Fresh corpus review (`m5-scoped-template-corpus.log`): 31 compiled, 26 positive artifacts
unchanged, five negative controls preserved, zero refused, zero updated. Fresh guard-composition
and loop-and-choice continuation Lean exports are byte-identical to the saved fixtures.
Their SHA-256 values are respectively
`00dd0f87ca5e659fa054d4e8908d534f7b06e02eb08f44242da17423b54bd7d3` and
`641a6711937bca960c588f6e879fbf858726448bed4449e201a03e12f52e8b19`.
The fresh CallLoop Lean and QEC exports also remain byte-identical:
`093b2c07295d9cf8a49585552cbebe5eefc2fb67fb0115b39cacefb388e5dca0` and
`5aa70f2f522c3977e7467e03d2e8f00bda7fa49c4e5b788142c5e0179871ac19`.
Export logs are `m5-scoped-template-export.log` and `m5-scoped-template-call-export.log`.

### M5 progress: raw exported straight-line callee correspondence (2026-09-15)

The exact internal-declaration requirement is now removed for straight-line callees containing
state delivery, canonical surgery, frames, decoded conditional frames and symbolic rotations.
The new backend uses the unmodified exported gadget table. M5 remains open for general
control-containing syntax, nested/ranked and descending calls, and admission coverage.

**Normalization under actual call frames.** `FramedOperandNormalization` proves that the existing
checked arithmetic normalizer and erasure of operand depths preserve interpreted factors,
distinct parents, logical bounds and shifted bands for every frame and environment. This is
not an erasure theorem for scoped relocation: that operation still requires origin depths.
`CanonicalProtocolNormalization.validity` preserves the entire unchanged `Protocol.Valid`
predicate, uniformly in code, parameters, frame and all caller histories. It also preserves
measured factors, final outcome pair and the five replay resource windows.

**Strict raw shape before semantic normalization.** `ProtocolSyntaxComparison.generate` first
checks that each actual eight-instruction protocol agrees with its canonical reconstruction.
That checks repeated allocation/preparation fields, merge/extraction/split cross references,
parent count and decode register/band agreement. Only then are arithmetic and operand depths
normalized for comparison. Normalized equality by itself is insufficient: it could erase a
raw syntactic disagreement that the existing validity predicate rejects. `Certificate.compatible`
derives the full replay comparison for every environment rather than assuming checker success
at a selected witness point.

`PrimitiveSyntaxComparison` covers frames, singleton decoded-record conditional frames, and
ppmrot. Its normalized key retains rotation sign, commuting flag, magic count, exponent,
physical/record bands, rounds and axis, as well as the conditional selector and Pauli factors.
The independent atomic decoder produces identical actions for every context after comparison.
Delivery comparison retains exact species and requires its band to agree syntactically with
the logical allocation. T/CCZ delivery has the compiler's literal unit count.

**Constructed body and call proofs.** `FlatBodyComparison.generate` consumes both complete
straight-line instruction lists, including each eight-instruction measurement and each paired
allocation/delivery. It constructs both decoding derivations at a structural syntax budget and
their replay relation. Unsupported control constructs are refused. Its fuel is computed from
the input syntax lengths; neither a semantic relation nor an environment is a matcher input.
`TargetReplayEquivalence.decoding_unique` identifies successful decodings at different syntax
budgets using the established fuel-extension theorem.

`ComparedCallTemplate.generate` combines checked source lowering, locality, the actual target
signature, and the finite body comparison. `Certificate.linked` connects the scoped framing
proof to the comparison's reference decoding by determinism, then constructs the retained-call
gate for the actual exported body. `ComparedCallBackend.calls` installs this construction in
the common compiler with arbitrary caller counters and positions. Source histories, record
return, active ports and full reservation state continue to come from the checked compiler
receipt. The backend accepts the selected data-family convention and identity call placement;
it does not contain a fixed gadget name or argument tuple.

**Actual artifacts and regression boundary.** `GeneratedComparedCall` proves that the raw
CallLoop refresh declaration passes the new generic gate, and that backend admission is
uniform in caller positions and counters. No declaration with restored metadata is substituted.
Its negative controls prove that an inconsistent helper preparation has an unchanged normalized
data key yet fails the shape gate, and that omitting the explicit plus preparation is refused.
`GeneratedComparedDispatch` compiles the complete parsed CallLoop source through this backend
with the unmodified exported gadget table. For all `i` and `n`, the generated main body has
source replay from the empty context and independent decoding at the derived budgets. Its
printed main body matches the saved output after administrative skip removal. The theorem's
main body is still generated syntax; printed equality does not establish the general raw-main
body normalization theorem.

`GeneratedPrimitiveComparison` uses the measurement/T-delivery/ppmrot prefix of the actual
RotationContext source and its unmodified exported prefix. Its tests compare fresh scoped
lowering with that prefix, decode it uniformly in context, and refuse sign and magic-count
mutations. The enclosing runtime guard is outside this straight-line prefix and is not claimed
covered by this syntax matcher.

**Remaining M5 gates.**
1. Extend the syntax comparison to guards, ranges, choices and calls, preserving selectors,
   simultaneous loop binding, branch reservations and target declaration resolution. Connect
   general raw main bodies and control-containing callee declarations through that comparison.
2. Extend callee construction to the common declared-family receipts for nested/ranked calls
   and calls inside descending bodies. Prove the cumulative symbolic-base/runtime-frame and
   scalar-binding relation at nested entry; zero-enclosing-frame entry remains the current
   generic framing interface.
3. Prove supported-form/admission coverage, including locality and syntax comparison, and
   finish installation across the intended production-facing paths. Existing fixture-specific
   proofs remain regression endpoints, not universal coverage.
M1-M4 remain complete. M6-M8 and their production OCaml/parser and whole-file quantum boundaries
are unchanged. This checkpoint does not claim M5 complete or replace its finish line.

Validation: all 45 new proof gates in 11 modules pass with only standard Lean axioms.
The 104-target integration build passed in 4,343 jobs
(`compiler/_scratch/m5-raw-callee-final.log`). The module list and source-hash/proof/format audit
are `m5-raw-callee-modules.txt` and `m5-raw-callee-audit.json`. The three new example clients are
registered in the root and review script; the PowerShell parser and scoped whitespace checks
pass. The full root build and full review script were not run. No OCaml behavior changed, and
no staging, commit or push was performed.

Fresh corpus review (`m5-raw-callee-corpus.log`): 31 compiled, 26 positive artifacts unchanged,
five negative controls preserved, zero refused and zero updated. Fresh CallLoop and
RotationContext exports are byte-identical to the saved Lean and QEC fixtures. SHA-256:
- CallLoop Lean: `093b2c07295d9cf8a49585552cbebe5eefc2fb67fb0115b39cacefb388e5dca0`
- CallLoop QEC: `5aa70f2f522c3977e7467e03d2e8f00bda7fa49c4e5b788142c5e0179871ac19`
- RotationContext Lean: `d8fdba8f30cf3f3e5494d65872d5911cef58ab586dce151a6fcf4f7c4d67db16`
- RotationContext QEC: `78889da65a8a57f090b2b55c2a707f59b2a612720825a269eff3be4e9acd2622`
The export logs are `m5-raw-callee-export.log` and `m5-raw-callee-rotation-export.log`.

## M5 progress: structural comparison through guards and ranges (2026-09-15)

`BodySyntaxComparison.generate` extends the existing strict protocol/primitive comparison to
runtime guards, retained ranges and lowered parameter choices. Its proof constructs both target
decodings for every environment and call frame, without enumerating witness values or loop
trips. Bounds are compared by the proved arithmetic normalizer; loop variables are bound to the
same value on both sides. `SelectorSyntaxComparison` preserves the ordered list of explicit
record pairs and refuses syndrome/seam selectors. Guard correspondence preserves both the
active branch and its untaken reservation ceiling. `NestedReplayEquivalence.trans` removes the
previous atom-only restriction on composing replay correspondences.

`ComparedProgramSyntax.generate` combines accepted scoped lowering, locality and structural
comparison. Its constructed decoder interprets the actual supplied target body, and its replay
theorem preserves the exact final cursors supplied by the source compiler proof. It does not
replace the source history construction with a semantic assumption about target syntax.

`ControlCallTemplate` and `ControlCallBackend` install this comparison for control-containing
callees in the common declared-call compiler. The signature, source body, target body, caller
position and generated return certificate are actual compiler data. The linkage theorem is
uniform in the parameter environment. These callees still use scoped body lowering, so nested
calls and descending-call bodies are not newly admitted by this construction.

`GeneratedControlComparison` accepts the complete unmodified RotationContext body, including
its guarded rotation and Y preparation, and rejects a changed guard selector. It connects the
complete LoopChoiceContinuation target body to source replay from the empty context for every
natural loop bound and every source fuel, and rejects an increased trip count. The independent
decoder consumes the raw exported body, not just its printed surface. `ControlCallee.qppm` adds
an actual exported callee with a retained loop around guarded Y preparation; its declaration
passes the generic structural admission and independent decoding checks.

`GeneratedControlCall.raw_correct` connects that example's entire raw main body and unmodified
callee table to source replay for every `n`, from an empty context. The common compiler supplies
the histories and budgets. Its small main-call normalization lemma is specific to this actual
export; it does not establish general raw call-syntax correspondence. The callee body's guard
and range correspondence comes from the generic construction. Proof elaboration stays bounded
by applying the history theorem to an abstract receipt before specializing to the generated
certificate; no new semantic assumption or proof escape is introduced.

Remaining M5 work:
1. General raw call-syntax correspondence, including calls within compared main/control bodies.
2. Common callee construction for nested/ranked calls and calls in descending bodies, including
   the cumulative symbolic-base/runtime-frame and scalar-binding relation at nested entry.
3. Supported-form/admission coverage and installation across the intended compiler paths.
   Locality and syntax comparison are sound sufficient checks; their universal acceptance for
   intended compiler outputs is not yet a theorem.

M1-M4 remain complete; M5 is still open. M6-M8, including the production parser/OCaml connection
and whole-file quantum composition, are unchanged.

Validation: 34 new proof gates in eight proof modules pass with only standard Lean axioms.
The 113-target integration build passed in 4,352 jobs (`m5-control-final.log`); the target list
and source-hash/proof audit are `m5-control-modules.txt` and `m5-control-audit.json`, all under
`compiler/_scratch`. New proof sources pass the LF/no-BOM, 100-column and proof-escape checks.
The review script parses and includes the new fixture's fresh export/hash checks and both new
example modules; the root import list includes them too. The full root build and full review
script were not run. No staging, commit or push was performed.

Fresh corpus check: 31 compiled, 26 positive artifacts unchanged, five negative controls
preserved, zero refused, zero updated (`m5-control-corpus.log`). Fresh guard-composition,
loop/choice-continuation and ControlCallee Lean/QEC exports match the saved artifacts exactly;
their hashes are in `m5-control-artifacts.json`. GeneratedControlCall's syntax comparison and
replay proofs concern the raw exported AST. The exporter/parser/raw-text association remains
the separate production boundary recorded in M6.

## M5 progress: common emitted-main receipt transport (2026-09-15)

`EmittedSyntaxComparison.generate` now compares one mixed program containing surgery
protocols, primitive instructions, preparation/delivery pairs, retained calls, guards and ranges.
Its `Compared.construct` theorem takes the existing compiler decoder and constructs the decoder
for the supplied raw body at exactly the same syntax and call-fuel budgets. The proof preserves
ordered selectors, iteration bindings, untaken-branch reservation ceilings, and the replay
relation. Callee bodies come from the original decoder and the same actual target gadget table;
the client supplies neither a second decoder result nor a callee semantic equivalence premise.

`CallArgumentNormalization` and `CallSyntaxComparison` prove numeric argument/base
normalization under arbitrary environments and enclosing frames. Family arguments remain
literal identifiers. `CallSyntaxTransport` additionally proves exact action-tree preservation
when only call syntax changes, including inside guards and ranges. `TargetShapeInversion`
provides the checked constructor inversions used by the combined comparison.

`DeclaredEmittedSyntax.transport` turns the comparison into a complete common compiler
receipt for the raw body. It preserves the returned compiler state, resource ordering,
allocation readiness, exact branch cursors, record extensions, port histories, and source/target
fuel functions. Higher call fuel is handled by the existing proved monotonicity theorem.
`DeclaredEmittedSyntax.generate` runs the common declared-family compiler and the finite
comparison, returning that raw-body receipt. This closes the general emitted-main syntax
transport obligation for accepted comparisons. It does not assert that every intended OCaml
output passes the comparison; that acceptance/coverage theorem remains a separate gate.

Actual-file evidence: `GeneratedEmittedSyntax.Loop.raw_correct` connects the entire raw
CallLoop body (CCZ delivery, surgery, retained loop and call) and its unmodified gadget table
to source replay from an empty context for every i and n. `Loop.installed_accepted` checks the
new common entry point on the same parsed program. `Control.raw_correct` does the same for
ControlCallee, whose callee contains retained looping and guarded Y preparation. No
fixture-specific expansion equality is used by these new endpoints. Changing the family of a
call inside the loop or deleting the main magic-delivery instruction is rejected. The separate
call-only tests accept neutral arithmetic rewrites and reject changed resource bases and
computed family identifiers.

`NestedCallFrame` proves the cumulative symbolic resource frame agrees with runtime entry
for a nonzero enclosing frame. It also proves scalar/index evaluation agrees away from the
four reserved resource names, including array and table-maximum bounds. A checked example
shows why relative-only binding is insufficient: enclosing physical base 10 plus relative
base 3 must enter at 13, not 3. This is a proved prerequisite; it is not yet integrated into a
common nested-callee construction theorem.

Remaining M5 gates (the prior general raw-main syntax transport gate is now discharged):
1. Construct raw callee linkage from common declared-family receipts for nested/ranked calls
   and calls inside descending bodies. Integrate the cumulative frame/scalar relation with
   full operand, record and source-context transport. The current generic callee backend
   still uses scoped body lowering, and the descending common-walk branch remains call-free.
2. Prove supported-form/admission coverage, including acceptance of intended compiler outputs
   by locality and syntax checks, and install the resulting callee construction across the
   intended common paths. Sound checks and successful concrete examples are not a coverage
   proof. The new emitted-main entry point does not close this remaining callee gate.

M1-M4 remain complete. M5 remains open for these two gates; M6-M8 and their OCaml/parser,
whole-file and quantum-boundary obligations are unchanged. No broader correctness claim is
made by the syntax transport result.

Validation: the 122-target integration build passed in 4,361 jobs
(`compiler/_scratch/m5-emitted-final.log`); all 48 proof gates in the nine new modules passed
with only standard Lean axioms. `m5-emitted-modules.txt` records the target list and
`m5-emitted-audit.json` records the source hashes and proof/format audit. The two new example
clients are registered in the root module and review script. The PowerShell parser and scoped
whitespace checks pass. The full root build and full review script were not run.

Fresh OCaml corpus review (`m5-emitted-corpus.log`): 31 compiled, 26 positive artifacts
unchanged, five negative controls preserved, zero refused and zero updated. Fresh CallLoop and
ControlCallee Lean/QEC exports are byte-identical to the saved fixtures; hashes are recorded in
`m5-emitted-artifacts.json`. The export logs are `m5-emitted-call-export.log` and
`m5-emitted-control-export.log`. No OCaml behavior changed in this checkpoint. No staging,
commit or push was performed.

## M5 progress: descending loops with retained calls (2026-09-15)

The common declared-family compiler no longer sends descending bodies through an empty-gadget,
zero-fuel fallback. `DeclaredRecursiveRecordCompiler.lower` recursively compiles both sizing
and positioned body passes with the same call backend, then returns
`DeclaredCounterReturn.certificate`. The emitted loop keeps an increasing allocation counter
and a decreasing source iterator in its singleton inner range. Calls remain calls in the QEC
syntax. Source and target call-fuel requirements, and target syntax budgets, are bounded by
proved finite maxima over the actual iteration environments.

`DeclaredCounterSchedule` constructs intermediate cursor and record histories from body
receipts. `DeclaredCounterSyntax` independently decodes the counter/singleton-range structure.
`DeclaredCounterReplay` and `DeclaredCounterExecution` connect it to the reversed source order.
`DeclaredCounterLowering` checks resource pitches, binder independence, lexical ranges,
allocation readiness and returned record summaries. `DeclaredCounterReturn.correct` returns
exact resource floors, record extensions and active-port histories to the caller. These are
conclusions of the construction, not per-iteration or post-loop inputs supplied by clients.

The administrative-counter proof now traverses arbitrary resolved calls, with an explicit
freshness check across source gadget bodies. `SourceCounterCalls.expand` preserves simultaneous
argument evaluation, partial placement maps, guards and call errors for every finite call fuel.
Its `generated_fresh` theorem derives freshness for every generated counter number from the
reserved-prefix hygiene condition. This condition matches the existing OCaml parser's refusal
of source identifiers beginning with `rv_`; it is not a new change to the language. A direct
native-parser test rejects a callee that attempts to read `rv_d0`.

The new actual `DescendingCall.qppm` fixture calls `refresh(j, j+1)` while j decreases. Its
OCaml export uses `rv_d0` for increasing physical/logical/record allocation. The common
`DeclaredEmittedSyntax.generate` entry point accepts the parsed source and unmodified raw
main body/gadget table. `GeneratedDescendingCall.raw_correct` connects that raw QEC body to
source replay from the empty context for every natural i and n, including zero trips. The
example also checks freshness for every generated counter number and rejects an ambient
counter leak in a gadget body. Fresh Lean/QEC exports match the saved artifacts byte-for-byte.

Cleanup: removed the unused `ofZeroFuelReceipt` adapter from `DeclaredReceiptIndex`. The new
common descending branch replaces its only caller; no Lean references to that adapter remain.
The existing call-free receipt interfaces and their still-used proofs remain intact.

Remaining M5 work:
1. Construct callee linkage from common declared-family body receipts, including nested/ranked
   calls and descending bodies inside callees. The common program walk now handles descending
   loops with admitted calls; generic callee templates still use scoped body lowering. The
   cumulative frame/scalar lemmas still need integration with full callee context/operand
   transport. This checkpoint closes the descending dispatcher restriction, not this remaining
   callee-template restriction.
2. Prove supported-form/admission coverage and finish installing the general callee backend.
   The reserved-counter freshness coverage lemma closes one hygiene condition, not universal
   compiler-output acceptance. Raw syntax comparisons remain sound sufficient checks.

M1-M4 remain complete. M5 remains open for these callee and coverage obligations. M6-M8 and the
OCaml/parser-to-Lean and whole-file quantum boundaries are unchanged.

Regression repair: `GeneratedDeclaredDescending.source_fuel` and `target_fuel` retain their
original statements. They now use a proved finite-maximum expression equal to zero, checked
by the kernel against the generated receipt. The old direct reflexivity term no longer fit
the new budget representation. This also avoids expanding the full receipt during elaborator
unification; no proof obligation or trust check is bypassed.

Validation: all 131 integration targets passed in 4,370 jobs
(`compiler/_scratch/m5-descending-final.log`). The source/format/trust audit records 37 accepted
proof gates across eight new and two modified proof modules, with only standard Lean axioms
(`m5-descending-audit.json`). This includes 31 new gates and the six retained gates in the
cleanup/regression files. `m5-descending-modules.txt` records the target list. The new fixture
and proof client are registered in the root and review script, including regeneration and
artifact comparison. The PowerShell parser and scoped whitespace checks pass. The full root
build and full review script were not run.

Fresh OCaml corpus review (`m5-descending-corpus.log`): 31 compiled, 26 positive artifacts
unchanged, five negative controls preserved, zero refused and zero updated. The new descending
fixture regenerates identically in both Lean and QEC (`m5-descending-artifacts.json` and
`m5-descending-fresh.log`). `m5-descending-counter-leak.log` records the expected native-parser
refusal of a callee reading the reserved counter. No OCaml implementation behavior changed;
this checkpoint extends the Lean compiler and proofs and adds an actual exported example.
No staging, commit or push was performed.

## M5 progress: complete nested-environment transport (2026-09-15)

Status: **M5 remains open.** This closes the full target-context/operand transport obligation
identified in the preceding checkpoint. It does not replace the remaining callee-body compiler
with the common declared-family compiler or prove universal acceptance of OCaml outputs.

`OperandEnvironmentAgreement` generalizes agreement outside reserved scalars to complete
logical operands, selectors, rotations and preparation deliveries. Arrays and non-scalar
metadata, including prior physical/record/syndrome histories, agree exactly. Loop binding and
simultaneous call entry preserve the relation. `NestedCallFrame` now supplies this complete
context relation for cumulative symbolic bases versus relative runtime bindings, for any
four enclosing resource offsets. The four hidden resource scalars are deliberately excluded;
`rv_database` remains observable and must agree.

`ProtocolEnvironmentAgreement.validity` preserves the entire existing raw `Protocol.Valid`
predicate under that relation. It covers declared merged types, repeated raw fields, explicit
helper preparation, parent count, logical bounds, extraction rounds/workspace, output pairs,
and resource disjointness. It applies to raw protocols without canonical reconstruction;
malformed syntax is not repaired and a failing validity check is not turned into success.
`compatible` also preserves the exact observations consumed by sparse replay.

`HygienicTargetSyntax.generate` is a finite checker on actual target bodies. It retains
protocols, primitive payloads, preparation species, selectors, range bounds and call ABI
metadata. `HygienicTargetTable.check` checks every raw gadget body; its `bodies` theorem
constructs the per-callee certificates from that one finite gate.
`HygienicTargetTransport.construct` follows a successful independent target derivation through
all those forms, including recursively resolved calls. It constructs the second decoding and
replay compatibility at exactly the same syntax and call fuel. Calls preserve simultaneous
argument evaluation; ranges preserve every trip, and guards preserve the reserved ceiling on
untaken outcomes. Target replay transport retains the exact final cursors and histories.
There is no additional per-callee decoding or semantic-compatibility premise on this path.

`NestedControlCallTemplate.generate` installs these checks around the existing scoped callee
constructor. `Certificate.construct` derives actual callee decoding under arbitrary enclosing
frames. `Certificate.histories` derives source-body replay from the generated compiler receipt
and ordinary initial cursor invariants; it does not assume source-body replay. Its source
body remains in the scoped constructor's supported class, while the general target transport
itself handles recursively decoded calls and all retained ranges, including descending loops
represented by their two emitted ascending ranges.

Actual-export evidence: `GeneratedNestedEnvironment` checks the unmodified CallLoop,
ControlCallee and DescendingCall gadget tables and the raw descending main. It constructs and
transports decoding of the actual CallLoop `wrapper -> refresh` body for arbitrary caller
environments and all four resource bases. The ControlCallee proof connects the generated
source loop/guard body to the raw callee under arbitrary enclosing frames. Negative controls
reject hidden-base reads in state-delivery bands, nested-call bases and extraction rounds.
A kernel-checked numerical counterexample shows why cumulative and relative hidden bindings
cannot simply be equated (physical base 13 versus 3 under outer physical offset 10).
These are proofs about the parsed/exported ASTs; they do not close the parser association boundary.

Exact remaining M5 work:
1. Construct relative/emitted callee linkage from the common declared-family receipt produced
   by `DeclaredCallBody.generate`, then install a recursive/ranked callee backend. In particular,
   replace `ControlCallTemplate`'s scoped body constructor so calls and descending ranges inside
   source callees use the common walker. The full raw target environment transport is now
   available; it is no longer a missing lemma or a client-supplied premise. The remaining work
   connects that transport with the common walk's symbolic relocation and return certificates.
2. Prove acceptance coverage for the intended supported OCaml forms and install that backend
   in the general entry point. Current syntax/locality/hygiene gates are sound sufficient
   conditions; their soundness does not establish universal compiler-output acceptance.

M1-M4 remain complete. M6-M8, including the OCaml/parser-to-Lean association and whole-file
quantum composition, are unchanged. No new axiom, service assumption or erased instruction was
introduced. No OCaml implementation changes were needed for this checkpoint.

Validation: all 138 integration targets passed in 4,377 jobs after the final source edits
(`compiler/_scratch/m5-nested-env-final.log`; target list `m5-nested-env-modules.txt`). The
source/format/trust audit records 41 accepted proof gates in seven new proof modules, with
only standard Lean axioms (`m5-nested-env-audit.json`). All new Lean files have LF endings,
no BOM, no lines over 100 characters, and no proof escapes. The actual-export proof client is
registered in the root module and example review script; the review script's parser and scoped
whitespace checks pass. The full root build and the full review script were not run.

Fresh OCaml corpus review (`m5-nested-env-corpus.log`): 31 compiled, all 26 positive examples
unchanged, five negative controls preserved, zero refused, zero updated. Fresh exports of
CallLoop, ControlCallee and DescendingCall match all six saved Lean/QEC artifacts byte-for-byte
(`m5-nested-env-artifacts.json`). No staging, commit or push was performed.

## M5 progress: common recursive callee linkage and installation (2026-09-15)

Status: **the common-receipt callee-linking obligation is closed; M5 remains open only for
supported-form acceptance coverage.** This replaces the two-obligation list in the preceding
checkpoint. It does not redefine supported programs to mean programs accepted by a checker.

`CanonicalRelocationFraming` preserves all canonical raw protocol validity fields under
symbolic relocation versus runtime call framing. `RelocatedCallEntry` proves the exact numeric
ABI correspondence: user arguments and family identifiers stay fixed, while the four resource
base arguments account for the captured caller frame. Nested scalar environments are connected
by the complete target-environment transport from the previous checkpoint.

`RelativeTargetSyntax.generate` checks relative raw-body locality, canonical shape, loop-binder
freedom and the actual target declarations. `RelativeTargetTransport.construct` then takes
successful decoding of relocated syntax and constructs decoding of the relative body under its
call frame. It handles complete protocols, primitives, all explicit state deliveries, guards,
ranges and retained calls. Nested body derivations come from the original independent decoder
and the checked raw gadget table. The same syntax and call budgets suffice; sparse replay,
including guard reservation ceilings, is transported without a new semantic body premise.

`CommonCalleeSyntax.generate` uses `DeclaredCallBody.generate` and therefore the common
`DeclaredRecursiveRecordCompiler.lower`, not the old scoped callee compiler. Two finite syntax
comparisons connect its emitted instructions through symbolic relocation to the actual exported
callee body. Internal lexical tags establish relocation locality; the final proof decodes the
original raw body and uses the established depth-erasing semantic comparison. The source
receipt's tree, budgets and histories are retained. `Certificate.construct` constructs actual
body decoding and compatibility for every declared parameter environment.

`CommonCallBackend.linked` derives the existing retained-call admission gate from this generated
certificate and the generated return bindings. `lower` constructs the complete call receipt.
`ranked` recursively supplies the same backend to callee bodies with a decreasing construction
budget. Thus recursive source-body compilation no longer requires an external per-callee
correctness, decoding, replay or linkage theorem. The emitted program still contains calls.
`CommonEmittedCompiler.generate` installs this backend automatically, using the source gadget
table's length as its finite construction bound. This bound is an admission limit; coverage
for intended acyclic source call graphs is still part of the remaining coverage theorem.

Actual production exports:
- `NestedCall.qppm` retains a main loop calling `wrapper`, which calls `refresh` to prepare Y
  and measure it. The entire actual main and gadget table use the new common entry point.
- `DescendingCallee.qppm` calls `wrapper -> refresh`, where refresh retains a descending loop
  with indexed Y preparations and record writes. Both callee calls and the descending loop go
  through the common source walk; actual emitted syntax is independently decoded.

`GeneratedCommonCallees.Nested.raw_correct` and `.Descending.raw_correct` connect each entire
exported main body to source replay from the empty context for all natural i and n, including
zero iterations. There is no example-specific backend, record-history witness, loop-summary
witness, body decoding or semantic linkage premise. Negative controls check insufficient static
call rank, removal of the explicit plus preparation, and an altered nested physical-resource
base. The last two are refusals by the common source-to-raw-output entry point itself.

Remaining M5 obligation: establish supported-form acceptance coverage, with explicit source
well-formedness, argument/placement, resource and call-graph preconditions. In particular, prove
that the common walk and its finite raw syntax/locality/hygiene gates accept the intended
OCaml outputs, and that the automatic construction rank suffices for admissible acyclic calls.
Do not infer this theorem from checker soundness or the new positive examples. Source/control
forms and administrative naming still need coverage auditing; no refusal is silently removed
from the intended scope by this checkpoint.

M1-M4 remain complete. M6-M8 and the source/parser/export association and whole-file quantum
composition boundaries are unchanged. Existing scoped/straight-line proof interfaces remain
because other examples still use them; no legacy code was deleted solely because a new entry
point now exists. No OCaml implementation behavior was changed.

Validation: all 148 integration targets passed after the final fixture regeneration, in
4,387 jobs (`compiler/_scratch/m5-common-final.log`; targets in `m5-common-modules.txt`). The
source/format/trust audit records 26 accepted proof gates in eight new proof modules, with
only standard Lean axioms (`m5-common-audit.json`). New Lean sources have LF endings, no BOM,
no overlong lines and no proof escapes. Both exports and the proof client are registered in
the root/review workflow, including fresh-export comparisons and regeneration. The review
script parses, and scoped whitespace checks pass. The full root build and full review script
were not run.

The descending fixture's source bit bound is `n+3`, so its indexed record writes have a
parametric declaration rather than an accidentally witness-only fixed size. Four freshly
exported Lean/QEC artifacts match the final saved examples byte-for-byte
(`m5-common-artifacts.json`). The OCaml corpus review compiled 31 files, with all 26 positive
examples unchanged and all five negative controls preserved: zero refused and zero updated
(`m5-common-corpus.log`). No staging, commit or push was performed.

## M5 progress: production control names and static choices (2026-09-15)

Status: **M5 remains open for supported-form acceptance coverage.** Reviewing actual exports
found two concrete acceptance mismatches in the common compiler. These are not new assumed
semantic premises or changes to the intended finish line.

The previous descending-counter choice used lexical depth minus one. Native `rules1.ml` uses
a separate threaded name supply, so sibling descending loops and descending loops nested below
ascending loops receive different names. An actual `DescendingNames.qppm` export was generated;
Lean kernel reduction confirmed that the previous common compiler refused it
(`compiler/_scratch/NamesBefore.lean`, `m5-names-before.log`, and the pre-change compiler snapshot
`DeclaredRecursiveRecordCompiler.before-names.lean`). Its native counters are rv_d0, rv_d1 and
rv_d2. The regression is preserved as a positive acceptance/correctness theorem against the
fixed compiler, without adding an obsolete compiler copy to the source tree.

`ControlNameSupply` separates administrative names from measurement names and lexical depth.
Sequences advance the supply by source syntax consumption; ascending loops do not consume an
extra name; descending loops consume one; retained calls consume one without traversing the
callee; static choices count only the selected arm. The sequence and loop arithmetic laws are
checked in Lean. `DeclaredRecursiveRecordCompiler.lowerWithNames` threads this supply through
the common receipt construction. Its existing `lower` entry retains its public signature and
starts each body with a fresh supply, including independently compiled callee bodies.
Dynamic choices use administrative names while receipt reindexing preserves their semantic
contracts. The actual emitted-syntax comparison remains mandatory.

Native lowering also removes parameter choices whose predicates fold to zero or one. The old
common walker retained both branches. `DeclaredStaticChoice.yes` and `.no` derive the actual
source branch decision from `ProductionPredicate.scope_sound` and caller scalar agreement.
They reuse the selected arm's histories, resource state, budgets, source fuel and independent
target decoding. No selected-branch hypothesis or proof about the omitted arm is required.
The common walker now applies these constructors when the predicate folds statically.

New production fixtures cover sibling and nested counter names (`DescendingNames`), a descending
callee below an ascending caller (`NestedDescendingCallee`), and mixed calls, dynamic choices,
both statically true and false choices, and following descending loops (`ControlNames`).
The latter retains a call and uses counters rv_d2 through rv_d6; the preceding measurement does
not consume a control name. Its source record declaration scales as 4*n+1.
`GeneratedControlNames` also checks the existing `ChoiceRecords` and `NestedChoice` exports
through the common automatic entry. Every positive endpoint quantifies over all natural i and n;
no witness enumeration substitutes for the parametric theorem. A negative mutation adds a trip
to a descending loop and must be refused by the common source-to-emitted-syntax entry.

Validation: the final integration build passed all 154 requested targets in 4,393 jobs
(`compiler/_scratch/m5-control-names-final.log`; target list `m5-control-names-modules.txt`).
The trust/format audit confirms 20 accepted proof gates in four changed proof modules, with
only standard Lean axioms (`m5-control-names-audit.json`). The five new common-entry proof
clients establish both acceptance and source replay/independent decoding for all i and n;
the changed-trip-count negative control is also checked. All new proof sources are LF, UTF-8
without BOM, at most 100 columns, and free of proof escapes; the existing compiler file keeps
its original line endings. Earlier common-callee and descending-call tests remain passing.

The corpus review again compiled 31 files: all 26 positive examples are byte-identical and all
five negative controls remain preserved, with zero refused and zero updated
(`m5-names-corpus.log`). Six newly exported Lean/QEC artifacts match their saved fixtures
byte-for-byte (`m5-control-names-artifacts.json`). All three new fixtures are registered for
fresh comparison/regeneration in `ReviewQecExamples.ps1`; the proof client is registered there
and imported from the root. The review script parses and scoped whitespace checks pass.
The full root build and full review script were not run. No staging, commit or push was performed.

Remaining work is still a universal acceptance theorem for the independently stated supported
source forms and call graphs, covering all finite local/index/record/resource gates and emitted
comparison. The administrative supply laws and successful example reductions do not prove that
the OCaml implementation is universally equivalent to the Lean traversal. The installed ranked
backend has an acyclic construction bound; it does not by itself establish coverage of native
structurally recursive gadgets. Any claimed coverage of those gadgets needs a separate
well-founded recursive receipt construction, not just a larger fixed rank. This is exercised
by actual corpus sources: `Examples/Lookup/Lookup.qppm` lines 168 and 192 and
`Examples/Lookup/LookupLegacy.qppm` lines 167 and 191 retain calls to `unaryQROMSegCoh` with d-1.
Native corpus regeneration succeeding is not evidence that these calls already have common
compiler receipts. M6-M8 remain open.

## M5 progress: recursive loop multiplicity and allocation counterexample (2026-09-15)

Status: **M5 remains open.** The existing `RankedCallCertificate` and `RankedLookupCalls`
already prove source-side termination and fuel stability for the actual recursive Lookup
body. This checkpoint adds resource reasoning needed by the recursive target construction;
it does not repeat or replace that existing source proof.

A concrete production bug was found in `rules1.ml:self_call_count`: it counted one syntactic
self-call beneath a retained loop as one recursive child, regardless of the loop trip count.
`RecursiveLoop.qppm` has a measurement followed by a guarded two-trip loop calling walk(d-1).
The compiler previously selected the unary resource recurrence for this binary recursive tree.
At depth two, it placed child roots at physical bases 3 and 9, even though the first child uses
nine physical ancillas. The regions overlap. This is an allocation defect, not a geometry issue
or a failure caused by insufficient proof fuel.

The old native Lean/QEC export is retained only as the negative
`RecursiveLoopOverlapFixture`. `RecursiveLoopResources.old_decodes` proves that its actual
independent target decoder succeeds; `old_overlaps` proves that the collected physical bands
are not pairwise disjoint. The corrected `RecursiveLoopFixture` is generated by the native
compiler. Its child roots at depth two are 3 and 12. `fixed_disjoint` checks all physical bands
against the declared capacity at depths zero through four. These finite checks are explicitly
regressions, not substitutes for a theorem at every depth.

The production counter now multiplies self-call counts by constant trip counts for ascending,
head-first and descending ranges, including nested loops. Ordinary parametric loops with no
self-calls still pass. Unknown recursive multiplicity is refused with a specific diagnostic;
there is no guessed resource frame. Counts saturate at three because the existing native
recurrence backend supports at most two children; saturation prevents count arithmetic from
overflowing into an apparently supported case. Exceptions are no longer swallowed as zero
self-calls. Calls and loops remain in the emitted program.

`SelfCallMultiplicity.generate` constructs a source-structural multiplicity certificate.
`Constant.sound` derives constant source-bound evaluation from checked index lowering and
folding. `Bound.sound` proves an upper bound on immediate self-call visits for every scalar,
array and placement context. It accounts for retained-loop trip counts, descending order,
parameter branch selection, conservative runtime guards, and embeddings. Loops whose bodies
have zero self-calls need no constant bound. It counts one body traversal, not recursive
descendants, and does not claim a formal connection to OCaml execution.

`RecursiveMultiplicityChecks.loop_bound` and `.lookup_bound` apply this generator to the actual
recursive-loop export and the full actual `unaryQROMSegCoh` source body: both have an upper bound
of two for every context. The Lookup proof includes its ordinary symbolic loops. An unknown
recursive trip count is rejected; an ordinary symbolic loop remains accepted.

`RecursiveResourceEnvelope` proves the unary and binary closed forms for all depths and all
per-level costs. The generic recurrence is nodes(k,0)=1 and nodes(k,d+1)=1+k*nodes(k,d).
`child_inside` and `children_disjoint` prove that the reserved child intervals fit inside their
parent and do not overlap. These laws apply independently to physical ancillas, logical
ancillas, records and syndrome storage. `underestimated_binary_child` shows uniformly that the
old unary child allowance is too small for a positive-cost binary child at the regression depth.
The example's `binary_regions` connects the binary closed form to those interval laws.

Validation: all 160 integration targets passed in 4,399 jobs
(`compiler/_scratch/m5-recursive-multiplicity-final.log`; target list
`m5-recursive-multiplicity-modules.txt`). The source/trust audit records 24 accepted proof gates
in four new proof modules, with only standard Lean axioms (`m5-recursive-multiplicity-audit.json`).
New proofs use UTF-8, LF, no BOM, at most 100 columns and no proof escapes.

The full OCaml `dune runtest --build-dir _build_m5_return` suite passed
(`m5-recursive-runtest.log`), including the new recursive multiplicity regression. Its controls
cover all three loop forms, empty ranges, nested multiplicity, overflow saturation, explicit
unknown-multiplicity refusals, retained call syntax, child bases and binary resource headers.
The corpus review compiled 31 files: 26 positive examples unchanged and all five negative
controls preserved, zero refused and zero updated (`m5-recursive-multiplicity-corpus.log`).
The corrected Lean/QEC export regenerates byte-for-byte (`m5-recursive-artifacts.json`).
Fresh export comparison, regeneration and proof-client build are registered in the review
script, and the proof client is imported by the root. The script parses and scoped whitespace
checks pass. The full root build and full review script were not run. No staging, commit or push
was performed.

Remaining M5 coverage work includes constructing complete recursive receipts by well-founded
induction: derive source-visible port/record histories and independent target decoding using
the checked rank, multiplicity and resource envelopes. The new arithmetic and multiplicity
proofs do not yet supply that recursive receipt or universal native-to-Lean acceptance. Existing
acyclic common compilation and M6-M8 keep their previously documented boundaries.


## M5 progress: recursive raw-target decoding is constructed (2026-09-16)

Status: **M5 remains open.** This checkpoint discharges recursive target-decoder production
for an independently described guarded self-recursive grammar. It does not equate successful
decoding with source equivalence, allocation validity, or quantum correctness.

`TargetBodyProduction` constructs a target derivation and sufficient syntax budget for complete
protocols, explicit logical preparation/delivery, primitives, guards, ranges and calls. A range
uses a proved finite maximum of the budgets required by its actual trips. Neither a successful
expansion nor a preselected successful syntax budget is required from a client.

`RankedTargetSyntax.generate` checks the actual raw QEC body. Self-calls must use the first
parameter minus one, have the right user arity and the exact two family identifiers, and occur
inside a recognized positive-parameter branch. Every loop binder must differ from that rank.
Runtime guards do not establish positivity. The branch check uses the proved index normalizer:
the native AST for the RecursiveLoop else-branch contains four Boolean subtractions, while the
printed QEC has two. Both have the same exact natural-number semantics.

`RankedTargetConstruction.Certificate.body` performs induction on call fuel, maintaining an
upper bound on the rank through loop bindings and decreasing it at every actual recursive call.
It checks the published declaration and resolves all five resource/data bases in the caller
before entering the callee. Other scalar values, arrays, loop trip counts and caller frames
remain arbitrary. Its `Certificate.call` constructs caller-entry decoding; `call_decodes` exposes
successful independent expansion; `call_stable` proves the identical tree at every extra syntax
and call budget. No recursive decoder premise or extra axiom is supplied by the client.

`RankedTargetExamples` checks the unchanged native RecursiveLoop export and a new full target
export of `Examples/Lookup/Lookup.qppm`. The RecursiveLoop main program decodes at every n with
call fuel n+1. The actual complete recursive Lookup body is admitted once and decodes at every d,
with arbitrary values of all its other parameters. The actual unaryQROMCoh wrapper is resolved,
and the entire actual Lookup main program decodes at every d with call fuel d+2, using the full
unmodified target gadget table. Calls and loops remain in the artifact. Six kernel-checked
negative controls reject absent positivity, nondecrease, rank shadowing, runtime-only guards,
wrong family identifiers and wrong arity.

Validation: 165 integration targets pass in 4,404 jobs (`m5-ranked-target-final.log`, target list
`m5-ranked-target-modules.txt` in `compiler/_scratch`). The source/trust audit covers 32 accepted
proof gates in four new proof modules, with only standard Lean axioms. Proof sources use UTF-8,
LF, no BOM, at most 100 columns and no proof escapes. The native corpus again compiles all 31
files: 26 positive examples unchanged, five negative controls preserved, zero refused/updated
(`m5-ranked-target-corpus.log`). Both new Lookup export artifacts regenerate byte-for-byte
(`m5-ranked-target-artifacts.json`); Lean also checks their source/QEC text freshness. The fresh
export, comparison and proof client are registered in `ReviewQecExamples.ps1` and imported from
the root. The review script parses. The full root build and full review script were not run.
No production OCaml code was changed in this checkpoint; no staging, commit or push was performed.

Remaining M5 work has two endpoints:

1. Construct complete recursive source-visible record/port histories and resource-return
   invariants, and prove their correspondence with these generated raw target trees. The new
   decoder result cannot simply replace a receipt's decoded field: that field must refer to the
   same tree as its source replay. The checked rank/multiplicity/envelope laws and this decoder
   construction are components of that proof, not a completed recursive receipt.
2. Prove acceptance coverage for independently specified supported source forms and call graphs,
   including the finite local/index/record/resource checks and emitted-syntax comparison. The
   existing acyclic common backend plus these examples does not establish universal acceptance.

The existing source rank/fuel proof remains in place; this work does not repeat it. M1-M4 retain
their documented completion status. M6-M8, including the parser/OCaml/artifact boundary and final
whole-file semantic composition, retain their existing open obligations.
