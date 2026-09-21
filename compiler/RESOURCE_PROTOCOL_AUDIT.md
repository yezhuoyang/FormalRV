# Resource protocol audit — 2026-09-17

Active scope: [R1–R4 resource completion plan](../FormalRV/Compile/COMPLETION_PLAN.md).
The active scope concerns omitted physical work and extraction correctness against the code.
User clarification: fault-tolerance proofs and new flag/cat-circuit design are out of scope.
The historical noise counterexample below is retained as a claim boundary, not a completion gate.
It does not resume the deferred whole-program quantum replay construction.

## Native measurement bands, parent demand and leaf cursors

`NativePlanMeasurements` checks each actual measurement leaf with the existing eight-step
`SurgeryEmission` template and `ProtocolSyntaxComparison`. The check retains explicit plus
preparation, one helper, `2*d` connection-check ancillas and records, exact parent extraction
ancillas/syndromes, both matching decoders and the split. The merged type must be declared
against the actual code and operand count. Positive `k` and `d` are checked.

Parent extraction uses the distinct scoped-parent count times `d * stabilizer_count`; its
reserved space may be the exact demand or the operand-count envelope used by `local_plan.ml`.
`Certificate.cursor_bounds` proves the demand fits the three charged cursor advances and
preserves the logical cursor. `Certificate.footprint` transfers the entire emitted footprint
to the existing template for every environment and call frame. Source operand resolution and
the allocation facts relating scoped parents to final addressed parents remain obligations.

`NativeParentCount` follows the OCaml equality cancellation and accumulation order. Its checked
proof connects that arithmetic to the existing `ScopedParentCount` definition for every natural
parameter/array environment. This was needed for native Examples whose equivalent arithmetic
was refused by the initial structural comparison; it does not weaken the distinct-parent rule.
Rotations additionally retain all four rebased source band endpoints and their two final
cursors; frame updates preserve resource cursors. Physical rotation implementations remain
outside this manifest check.

The exporter computes the strongest combined gate once and derives the older root, structure
and reservation certificates by projection. The review script also includes fresh custom
`[[4,2,2]]` shared-parent and imported/local-scope Examples. No new OCaml lowering defect is
claimed in this checkpoint; it closes independent validation gaps affecting resource claims.

The ten negative controls preserve the previous structural/reservation checks while removing
helper/check/outcome/syndrome capacity, omitting or overlapping parent workspace, referencing
an undeclared merged type, losing a syndrome cursor, or changing rotation placement/advancement.
All ten are rejected by the new gate. The fresh batch has ten accepted Examples, including
`30_LoopMerge`, `40_GadgetLoop`, recursive/descending control, growing rotation workspace,
the custom `[[4,2,2]]` shared-parent example and separate logical allocation scopes.

Validation: `_scratch/native-parent-measurements-verified.log` checks all general theorems;
`_scratch/native-measurements-fresh-verified.log` checks all ten freshly exported plans and the
projected proof interfaces. Native surgery-completion and lowering-plan regressions pass in
`_scratch/native-measurements-surgery-regression.log` and
`_scratch/native-measurements-plan-regression.log`. Development logs with arithmetic-comparison
refusals or an incorrect projection-lemma spelling are superseded by these final checks.
The final integrated build is recorded in `_scratch/native-measurements-release.log`.
No full root build or complete release-script execution is claimed.

## Native loop reservations and preparation widths

`NativePlanReservations` adds a separate gate over actual native plans. For every ascending
or descending loop it checks zero-based child resource cursors, the child allocation depth,
four pitches against `SymbolicBoundWalk`, final cursor advancement, and exact equality of the
emitted body with `ProgramRelocation.program`. This checks every relocated address, including
hidden call bases and scope-sensitive logical operands/selectors, rather than instruction shape
alone. Calls and loops remain parametric. The existing bound and placement proofs are reused.

`pitch_bound` and `reservation` establish the all-environment per-trip demand bound and that
each trip's reserved footprint fits the total reservation. `loop_placement` recovers exact
relocation from admission. `preparation_width` establishes one logical block for T/Y and three
for CCZ, starting at the entry logical cursor. Guard, choice and embedding cursor seams are
checked separately from their active-port metadata. The exporter emits `reservations_checked`.

The new `ReservationLoop.qppm` exercises all four resource spaces with nonzero entry cursors,
CCZ preparation, surface-d3 extraction and a rotation whose workspace grows with the binder.
Mutation controls coherently alter emission and totals: omitted loop relocation, a one-block
CCZ delivery, and zero pitches in each of the four spaces. The previous structural checker
accepts these mutations; the reservation checker must reject them.

The recursive CCZ example exposed an overly strict arithmetic comparison in the new checker:
the native compiler combines successive constant increments. Reusing the existing proved
index normalizer resolves it without a new arithmetic assumption or an OCaml lowering change.
This gate does not yet validate measurement/call leaf demand, source operand resolution or
final file-header bounds. Composing disjointness also needs entry-cursor/binder freshness;
the numerical reservation theorem takes a fixed entry base. Those remain explicit obligations;
loop cursor checks alone cannot prove the full resource theorem.

Validation: `_scratch/native-reservations-verified.log` records the successful targeted Lean
build, all six allocation mutation controls and the previous structural controls (4,058 jobs).
`_scratch/native-reservations-fresh.log` records eight fresh plan artifacts checked in one Lean
process, including both corpus Examples, recursive calls/CCZ, descending control and the growing
workspace case. `_scratch/native-reservation-regression.log` records the passing native plan
regression. Both saved plans and QEC files match fresh exports; the review script parses and
checks their freshness automatically. All new proofs pass `#verify_clean` with standard axioms.
These final logs supersede development failures from a comparison limitation and a control-file
syntax error. No full root build or complete release-script run is claimed.

## Native lowering structure and mandatory work

`NativePlanCoverage` extends the old root-only plan association with checks throughout the
actual exported lowering tree. It checks the source children in order; exact sequence output
and state connections; retained guard/choice bodies; ascending and descending loop bounds;
call names, arity and source arguments; and code-derived extraction/decode/rotation rounds.
Loop relocation must preserve instruction structure and resource-relevant parameters. Calls
and loops remain symbolic. `sameIndex_sound` proves accepted index comparisons preserve values
for every scalar/array environment, without selecting a numerical witness.

Mandatory leaf recipes are checked against `local_plan.ml`: a measurement contains helper
allocation and plus preparation, check allocation, merge, parent extraction, both decoders,
and matching split. Magic preparation contains its logical allocation and the correct T/CCZ/Y
delivery; symbolic rotation retains its sign, exponent and magic count. This prevents a missing
leaf from passing merely because the parent plan was also changed to omit it.

This is structural/resource coverage, not a full semantic compiler theorem. The new checker
does not establish operand/port resolution, relocation of individual addresses, band extents,
or the local quantum instrument. Those remain obligations for the existing local protocol and
resource certificates. In particular, loop instruction-shape equality is not an allocation proof.

The exporter now emits `structure_checked` alongside `roots_linked`. The review command generates
fresh symbolic rotation/branch/descending-loop plans plus the actual `30_LoopMerge.qppm` and
`40_GadgetLoop.qppm` Examples, and batches their proofs in one Lean process. The retained recursive
CCZ plan is regenerated as well. Mutation controls cover missing/duplicated children, erased child
output, a broken sequence connection, a coherently deleted preparation and incorrect rotation rounds.
The first four leave root association unchanged; the coherent deletion changes both the plan and
target consistently, and the new leaf check still rejects it.

Validation passed: the targeted Lean build and all mutation controls
(`_scratch/native-coverage-final-lean.log`); all six fresh native plan exports in one kernel-checked
batch (`_scratch/native-coverage-batch.log`); and the native lowering-plan regression
(`_scratch/native-coverage-regression.log`). The retained recursive QEC is identical to its fresh
export. The review script parses and now runs the batch automatically. No full root build or
complete release-script run is claimed. This closes validation omissions; no new OCaml lowering
defect was found in this checkpoint.

## Rotation manifest admission

The existing Lean `RotationValid` contract exposed two missing native admission checks.
Before the fix, actual parsed source rotations with `anc[5,2)` or `c[7,4)` passed R1.
Public R2 also accepted a surface-d3 rotation with its code-derived rounds changed from
three to one or zero. For five magic states and eight checks, this changed the emitted
internal syndrome demand from 120 records to 40 or zero. The reproducer is recorded in
`_scratch/rotation-admission-before.log`.

`Qec_rotation_resources` now rejects statically reversed workspace bands before R1 advances
its allocation cursors. Public R2 applies the same check and requires the folded round
expression to equal the declared code rounds, across the root, gadgets, guards and loops.
Equivalent constant expressions and empty ordered bands remain supported. Symbolic band
ordering still requires a valuation-dependent certificate; this native gate does not prove it.

`RotationMatching.resource_manifest` derives the exact declared internal syndrome count,
code rounds and ordered bands from accepted source/target matching. Its targeted Lean build
and `#verify_clean` passed (`_scratch/rotation-manifest-lean.log`, standard axioms only).
The count is the opaque service's manifest, not a proved number of physical measurements.
Strict resource certification still refuses an opaque rotation without an implementation
contract. No fixed latency or fault-tolerance claim is justified by this admission fix.

Validation: `rotation-admission-final.log` checks actual emitted rounds/120 records, parsed
mutations, nested sequences/guards/loops and gadget bodies, plus valid constant-folded rounds
and empty bands. `rotation-resources-final.log` preserves exact reservation and rebasing checks.
Fresh exports contain six original rotation fixtures and nine mutations, with ten exporter
refusal controls; both aggregate fixtures and `RotationContextFixture.lean` match the retained
examples after line-ending normalization. The Examples corpus passes: 33 sources, all 28 positive
QEC artifacts identical, five negative controls preserved (`rotation-corpus-final.log`).
These are targeted checks; no complete native suite or root Lean rebuild is claimed here.

### Rotation service boundary and timing audit

The existing generic call-contract machinery does not close the opaque rotation boundary:
`VerifiedResources.supported` and `Protocol.recordsOK` refuse both rotation opcodes, and
`Lifetimes.shapeOK` accepts a private `work` field only on magic-state delivery. Merely adding
a reservation profile would therefore not establish rotation workspace lifetime or protocol
admission. Keep these fail-closed checks until a source-bound implementation interface covers
those obligations. For QEC-only resource claims, retain the declared magic count and reserved
bands; do not make their accounting depend on a new physical runtime theorem.

The native timing helper returned `-4611686018427387904` for `max_int + 1` on this host
(`_scratch/rotation-timing-before.log`). Both lowering and `hold_of` now use one checked
`rotation_hold_ns` helper. The main lowering path already refused this overflow later in its
checked clock update; this fixes an inconsistent helper boundary, not a demonstrated accepted
whole-file undercount. The nominal duration is still not a physical cost law for synthesis.

Targeted validation: rotation timing, admission and allocation regressions; the broader surgery
audit (33 Choi-channel cases and signed/symbolic/guarded rotation cases); and resource lifetime
regressions all pass. Logs are `_scratch/rotation-timing-*.log`. The existing Lean natural-number
timing semantics did not change. No new physical rotation contract or full-suite result is claimed.

## Extraction completeness against the declared code

`SignedExtraction.checked_branch` already identifies the complete ordered ideal measurement
instrument, including signed and non-CSS stabilizers. The new `ExtractionMeasurementCount`
connects that certificate to actual physical measurement instructions: precisely
`rounds * stabs.length`. It derives the count from accepted tokenization and execution-order
permutation, not a new compiler-reported total. The general theorem and its dependencies pass
`#verify_clean` (`_scratch/extraction-count-direct.log`). This is an accepted-region theorem,
not universal acceptance of all source programs and not a fault-tolerance proof.

The native exact-Pauli audit passes 128 emitted readout identities, 1,868 preserved code/logical
observables and 392 rejected mutations across surface d3/d5, Steane, LP2, five-qubit, YY and
signed codes, on both data and encoded-ancilla placements. All four signed extraction examples
were regenerated. Two stale five-qubit helper bodies were refreshed to release check ancillas
immediately after measurement; their root circuits and runtimes are unchanged. All 12 emitted
QEC/system/source-reflection files now match (`_scratch/extraction-count-native.log`). No new
OCaml extraction defect was found in this audit.

The review script also passed multiple filenames to a single `lean` invocation at two audit
sites. Lean rejects this with `Expected exactly one file name`, reproduced in
`_scratch/extraction-review-argument-regression.log`. The script now invokes each file separately
and includes the extraction mutation/freshness controls in its release checks.

Final validation: `_scratch/extraction-count-final-lean.log` reports a successful targeted build
(3,850 jobs). It includes the current five-qubit and signed five-qubit resource certificates,
both file-freshness equalities, eight preparation/axis/sign/measurement/decoder/round mutation
controls, and the derived eight-measurement result. All new proof gates accept standard axioms
only. The initial combined run rejected a stale September 10 unsigned-five-qubit cache; rebuilding
that dependency resolved the freshness failure. Scoped whitespace and review-script syntax
checks pass. This checkpoint does not claim a full root build or full release-script execution.

## Canonical surgery completion admission

The public `Rules2.compile` entry point accepted four mutations of actual R1 output:
deleting parent extraction together with its syndrome decoder; deleting the connection-check
decoder; changing that decoder from three rounds to one; and deleting the final split.
`surgery-completion-before.log` reproduces all four admissions. This is a public admission
defect, not evidence that ordinary R1 lowering spontaneously dropped those instructions.
Preparation/band validation alone did not enforce the rest of the local protocol.

`Qec_surgery_completion.validate` now requires the complete `Local_plan.measurement_body`
tail: matching parent extraction, its syndrome decode, full connection/bare outcome decode,
then the matching split. It checks round counts, record bands and the active merge identity.
Regions cannot remain open at file/gadget/control boundaries. Complete regions inside calls,
loops and guards remain supported. Standalone extraction outside a merge is unchanged.
Equivalent alternative surgery protocols need a separate rule; this admits the compiler's
canonical protocol rather than inferring arbitrary quantum equivalence.

`SurgeryCompletionAudit` reuses the existing independent `SystemSurgery.check` on the actual
197-instruction Steane Y circuit. It proves that the corresponding omissions and wrong round
count are rejected, and that the truncated candidates contain fewer operations. Both native
source/system fixtures regenerate unchanged. This neither adds FT overhead nor proves a noisy
surgery protocol. The later scope clarification removes connection-check FT design from R1.

The targeted Lean build passed in `surgery-completion-lean.log` (3,745 jobs), with all new
proofs accepted by `#verify_clean`. The QEC corpus passed the new admission gate: 33 sources,
28 unchanged positive outputs, five preserved negative controls (`surgery-completion-corpus.log`).
The final complete native regression command passed (`surgery-completion-verified-suite.log`),
including the corrected gadget/control-boundary test. Earlier suite output contains the
test-construction error fixed before that successful rerun; it is not a remaining failure.
Review-script parsing, fixture freshness, proof-width and scoped whitespace checks passed.
No full root Lean build or full review-script execution is claimed.

## Fixed: descriptor-free batch measurements became routing only

`Rules2.lower` previously accepted `MergeBatch [[Z data[0]]; [Z data[1]]]` and emitted one
`Route`, with zero measurements, zero check ancillas and no syndrome extraction. There was
no explicit protocol descriptor from which to reconstruct that missing work. This is an
OCaml AST-entry defect: current R1 does not emit this legacy constructor and the strict QEC
text reader does not admit it. It is not a claim that the shipped QPPM corpus used that path.

The branch now refuses with a diagnostic requesting individually described canonical surgery
blocks. This aligns it with the existing refusals for descriptor-free merge/conditional merge
and region request/release forms. The legacy routing implementation was removed; the syntax
constructor remains for compatibility with readers/exporters and explicit rejection.
Native regression covers both `Rules2.lower` and the public `Rules2.compile` entry point.
`resource-protocol-before.log` preserves the original route-only output observation.

## Found: bare Steane extraction is not justified as an FT implementation

The witness comes from the actual `Rules2.surface_round` output and `Code.steane` declaration,
not a manually substituted extraction circuit. The first X check has support `[3,4,5,6]`.
After the second CNOT, insert one X fault on its syndrome ancilla. The remaining CNOTs produce
the data error `X5 X6`; the ancilla's X readout does not reveal that fault.

Compare a single data error `X0` before the round:

| Observation | Ancilla hook fault | Single data error |
| --- | --- | --- |
| Resulting data error | `X5 X6` | `X0` |
| Complete six-bit syndrome | `000001` | `000001` |
| Later ideal-round syndromes | `000001` each round | `000001` each round |
| Anticommutes with declared logical Z | No | Yes |

`ExtractionFaultFixture.lean` reflects the native code declaration and circuit. Allocation/H
is represented as preparation in its actual basis; virtual routing has identity quantum
action and is omitted from the fault model. `ExtractionFaultAudit.lean` reuses the existing
Pauli/CNOT conjugation rule, propagates the concrete fault, and states indistinguishability
for any number of subsequent ideal rounds. Its final obligation says that no syndrome-only
Pauli correction can have the required logical parity for both cases. This is a local Pauli
fault-model result, not a threshold theorem or a proof about arbitrary noisy quantum channels.

Resource consequence: the actual bare-check circuits and their counts can be audited, but
their current one-check-ancilla protocol cannot silently stand for a verified FT extraction.
Increasing the repetition count alone does not distinguish this pair. An FT resource theorem
needs an applicable extraction protocol contract plus all of its workspace, verification,
repeat/retry and maintenance costs. No arbitrary number of extra ancillas has been invented
as a purported repair. Protocol selection/accounting remains R1 work.

`Rules2.check_guards` now reports this concrete boundary for extraction-containing inputs.
Existing `QParamSpecSys.VerifiedResources` certificates already state that they certify
resources/protocols, not fault tolerance; their theorem statements are unchanged.

## Other audit findings retained as explicit obligations

### Canonical helper preparation admission (R1/R2/R4 follow-up)

Deleting or duplicating `PrepPlus` in actual R1 Steane output previously still passed
`Rules2.compile`. R2 checked allocation extents, but not the canonical preparation prefix
required by the existing `SystemSurgery.decode` protocol. This is an admission gap: a shorter
or changed circuit was emitted without establishing that it implements the verified local
protocol. It is not a claim that every circuit outside that grammar is semantically wrong.

`Qec_surgery_preparation.validate` now requires the matching helper allocation, one `PrepPlus`,
and matching check allocation immediately before every canonical merge, ignoring `Skip` and
sequence association. Calls, guards and loops cannot export a partial prefix. Complete
protocols inside them remain permitted; every gadget body is checked separately. The public
R2 entry point and the QEC corpus audit both run this check. Direct low-level circuit builders
remain test/implementation APIs, not this whole-file admission boundary.

This deliberately accepts the compiler's canonical protocol grammar. Handwritten equivalent
circuits with intervening operations need a separate supported protocol rule; the checker does
not infer quantum states or assume that repeated Hadamards prepare plus. Existing band, code,
scope, lifetime and local quantum checks remain separate obligations.

`SurgeryPreparationAudit` reuses the existing physical recognizer: actual helper preparation
is present exactly once, deletion and duplication are rejected, and the generic exact-spine
theorem retains the helper reset/Hadamard/check-allocation prefix. It reads the current system
file and checks equality with the resource certificate's input.

Regeneration exposed an older surgery fixture containing a width sentinel and an outdated
logical-ancilla release schedule. Both the system fixture and its source reflection were
refreshed. The old parent-check proof also assumed every row's sign was positive; its proof
now uses the existing `denseOper_real` theorem, without changing its statement. The review
script checks native freshness of both fixtures and the new preparation audit.

### Extraction implementation sites that an FT contract must cover

Production follow-up: `Rules2.compile ~maintenance_contract` now threads the selected profile
through root, gadget and recursive-estimation contexts to the shared `maintain_block` builder.
This covers implicit idle data, encoded blocks/families, Y+ preparation maintenance and
reusable readout restoration. Quantum and record strides are separate in both data and
encoded-family loops; a larger workspace/flag contract cannot reuse the bare check-count
stride. All internal services remain explicit contract assumptions and are charged by the
new mixed-file `QParamSpecSys/ContractedMaintenance` admission, using the existing interpreters.
The common profile type and validity check now live in `Extraction_contract`.

The actual `Examples/ContractedExtraction/Maintenance.qppm` input declares three Steane blocks
and measures Z on block 0. Its R1/R2 file retains surgery and explicit parent extraction and
uses two contracted jobs for the idle blocks. Each job names 24 workspace qubits and 21
records in disjoint bands. The whole-file Lean certificate verifies a 52-qubit peak and
returns to 21 live data qubits; its six service capacities include the internal reservations.
The source text, exact declared code and system artifact are checked independently. Removing
an opaque job or workspace, changing its record/footprint contract, and reducing peak or
internal gate capacity are rejected. This is a resource certificate and finite coverage
example, not a general source-lowering theorem or an FT proof for the mixed file.

This mode currently refuses nonliteral maintenance round counts; a source witness cannot
justify every loop iteration or runtime parameter domain. Outer loops/calls and resource
addresses remain parametric. Source-addressed extraction, surgery connection checks and
symbolic rotations remain outside this integration. The ordinary concrete mode is unchanged.
The secondary nominal `hold_of` extraction-duration branch also now uses checked arithmetic,
closing the second copy of the overflow calculation identified by the earlier direct audit.

Validation: the full OCaml suite passed (`_scratch/maintenance-contract-suite.log`), followed
by current-binary direct and production contract regressions. The corpus now contains 32
sources: all 27 positive artifacts match regeneration and five intentional negative controls
are preserved (`maintenance-contract-corpus.log`). All four maintenance artifacts match a
fresh export. The final Lean build passed all 3776 jobs, including raw QPPM parsing, complete
QEC text/summary binding, mixed-file resource admission and mutation proofs
(`maintenance-contract-final-lean.log`); no new axioms or unfinished proofs were introduced.

First contract-backed slice: `Contracted_extraction.compile` is an explicit opt-in native API
for a complete single-block extraction followed by decode. It preserves symbolic rounds and
emits allocation, opaque extraction, decode and release. A supplied contract binds the exact
signed code, minimum rounds/time, workspace and records per round, and all six additional
instantaneous service costs. It does not attach an FT claim to the bare concrete circuit.
`Compile/ContractedExtraction.lean` checks this source/interface and reuses the existing
lifetimes, protocol and machine resource interpreters. Its automatic `certify` requires no
caller-supplied execution history. The implementation's behavior and full demand remain
explicit assumptions; illustrative contracts are not verified FT implementations.

`Examples/ContractedExtraction` contains native QEC/system output and a checked source
reflection. Its illustrative witness reserves 16 workspace plus 7 data qubits, produces and
decodes 14 records, and charges every service axis. Mutation checks cover omitted/duplicated
instructions, missing emitted allocation/workspace/records, insufficient capacities/time,
and a changed code. The ordinary strict certificate still refuses the opaque instruction.
Freshness is registered in the example review script. The original direct slice is complemented
by the maintenance integration above; surgery and source-addressed extraction remain open,
so this does not close R1.

Reviewing the existing abstract hold exposed unchecked native machine arithmetic:
`4 * gate2q_ns + measure_ns + reset_ns` could wrap before becoming a checked index.
`Rules2.idle_hold_idx` now uses checked natural multiplication/addition; a `max_int`
gate latency regression is refused. The emitted timing model is unchanged for valid inputs.

Validation: full Dune suite passed (`_scratch/contracted-extraction-suite.log`); the 31-source
corpus regenerated with all 26 positive examples unchanged and five negative controls
preserved (`contracted-extraction-corpus.log`). The new native negative controls and three
generated-file freshness checks passed. Lean checked the generic resource results and actual
artifact certificate, including all mutation theorems, with no added axioms or unfinished
proofs (`contracted-extraction-final-lean.log`).

The following is an inventory of existing builders, not new cost semantics. Counts below are
fresh virtual acquisitions/records; they are not peak simultaneously live qubits.

| Site | Current builder and resource obligation |
| --- | --- |
| Surgery connection and bare-helper checks | `merge_circuit`: one plus helper, two fresh check ancillas and two records per round |
| Addressed parent extraction | `Extract`/`surface_round`: distinct parents times rounds times declared check count |
| Other live data and encoded blocks | `idle_addressed`/`maintain_block`: the same check resources for every non-excluded maintained block |
| Encoded Y+ preparation | `PrepState`: actual encoder gates followed by `maintain_block` |
| Reusable data after logical readout | `MeasLogical`: code-check restoration and decoding; consumed magic ports are treated separately |
| Symbolic rotation | `PpmRot`: opaque implementation boundary, still refused by the strict physical resource certificate |

Replacing only `surface_round` is insufficient: surgery has its own check builder. The
abstract FT service integration and complete accounting for these sites remain open; this audit does
not treat the current bare circuits as an FT implementation.

### Native factory latency admission (R1/R3 follow-up)

The actual `Rules2.compile` path accepted a Steane T delivery with a 100 ns machine hold
and an authored 500 ns minimum factory latency. Workspace was paid, but the output and its
workspace could be used/released before the contract allowed. The reproducer constructs a
typed QEC allocation and delivery, parses the factory declaration, and inspects the emitted
hold; this is a native output defect, not an accepted Lean certificate counterexample.

`Factory_decl.check_latency` now requires exactly one positive declared latency no larger
than the request hold. `Rules2` checks it before workspace allocation or clock advancement.
Missing and duplicate fields are rejected for direct OCaml API callers too. Existing synthetic
test contracts now state their test-machine latency instead of leaving the field absent.
The compiler refuses conflicting input; it does not rewrite the user's machine specification.

The existing `VerifiedResources.factoryFits` already enforced this boundary. The generic
`FactoryAdmission.insufficient_hold_refused` theorem exposes it directly. The new
`DeliveryPorts.LatencyAudit` uses the actual existing Steane T and joint CCZ files: their real
contracts pass, while changing the request hold to 100 ns fails. These are local timing
admission results, not a proof of factory output fidelity or OCaml runtime execution.

The full abstract FT extraction integration remains open. A factory resource contract cannot simply
be attached to a bare extraction circuit: the earlier fault witness still applies. Selection
must bind the code/check observables and protocol, and its emitted service must charge the
chosen workspace, syndrome records, latency, internal services and bounded retries. In
particular, parent-code extraction and surgery connection checks both need coverage. This
checkpoint fixes the concrete timing defect found while reviewing that contract boundary;
it predates the limited opt-in extraction service documented above.

- `PpmRotate` is opaque at the system layer. It carries magic/round/decoder-load fields, but
  does not carry both QEC scratch bands into a certified physical implementation. The strict
  `VerifiedResources.supported` check already refuses it. Do not advertise Shor rotations as
  having a complete physical certificate merely because their QEC bands or magic counts exist.
- Native parent extraction allocates fresh ancillas per check/round and deduplicates addressed
  parents. Magic delivery uses encoded block extents and explicit factory workspace. Existing
  regressions/proofs cover these rules; this checkpoint does not reprove them or infer FT from
  their ideal correctness.

The new regression and reflected fixture are registered in `ReviewQecExamples.ps1`, including
regeneration, freshness, Lean build and direct proof checking. Validation results are recorded
below. R1–R4 remain open; these findings change actual admission and
the permitted interpretation of resource results rather than adding semantic prerequisites.

## Validation

- `resource-protocol-before.log`: original local R2 accepted two batch requests and emitted
  only routing; the native Steane fault witness is reproduced independently.
- `resource-protocol-native.log`: both fixed R2 entry points refuse the unsupported batch;
  canonical compilation succeeds and its guard report states the FT boundary.
- `resource-protocol-lean.log`: targeted build passes (3,621 jobs); all seven audit obligations
  pass `#verify_clean` with only `propext`. No new axiom or unfinished proof is introduced.
- `resource-protocol-direct.log`: direct Lean check passes, separately from the Lake build.
- `resource-protocol-suite.log`: full native suite passes, including surgery instruments,
  extraction pullbacks/mutations, maintenance, magic, rotation and recursive allocation tests.
- `resource-protocol-corpus.log`: all 31 sources regenerate; the 26 positive artifacts remain
  byte-identical and the five negative controls are preserved.
- `resource-protocol-fresh.log`: the reflected code/circuit fixture is byte-identical to fresh
  native output. Review-script syntax, scoped whitespace and handwritten Lean width checks pass.

No full root Lean build or complete `ReviewQecExamples.ps1` run is claimed. The emitter-to-fixture
link is checked by regeneration; this is not a proof of the execution of the OCaml runtime.

Factory latency follow-up validation:

- `factory-latency-before.log`: native 100 ns delivery / 500 ns contract reproduced before fix.
- `factory-latency-native.log`: corrected public/direct lowering and symbolic batches pass.
- `factory-latency-suite.log`: full Dune regression suite passes after the fix.
- `factory-latency-lean.log`: targeted build passes (3,840 jobs), including the general rejection
  theorem and both actual-file controls. New proofs use only `propext` and `Quot.sound`.
- `factory-latency-fresh.log`: all 11 DeliveryPorts source/QEC/system artifacts regenerate
  byte-identically; the review script now checks this manifest before Lean certification.
- `factory-latency-corpus.log`: 31 QPPM sources checked, 26 unchanged positive QEC artifacts,
  five preserved negative controls. Script parsing and scoped whitespace checks also pass.

Surgery preparation follow-up validation:

- `surgery-preparation-before.log`: missing and repeated helper preparation accepted before fix.
- `surgery-preparation-native.log`: public admission rejects missing, repeated and guard-only
  prefixes; complete loop/guard blocks and canonical text round-trip remain accepted.
- `surgery-preparation-suite.log`: full native regression suite passes.
- `surgery-preparation-corpus.log`: all 31 generated QEC trees pass the new prefix gate;
  26 positive artifacts remain identical and five negative controls are preserved.
- `surgery-preparation-fresh.log`: regenerated source reflection and system file match the
  refreshed saved fixtures. This replaces the earlier stale-fixture comparison failure.
- `surgery-preparation-verified.log`: final targeted Lean build passes (3,745 jobs), including
  the repaired existing surgery certificate, new preparation proofs and current-file equality.
  The refreshed resource certificate retains 197 operations, a 15-qubit peak, and seven live
  data qubits after all temporary qubits return. New proofs use only `propext` and `Quot.sound`.

The initial build exposed the old signed-row proof failure; the final log above supersedes
that failed attempt. No full root build or complete review-script run is claimed.

## Addressed extraction and coupled decoder transfer

R1 integration now covers both addressed parent checks and implicit maintenance through
`Rules2.compile ~extraction_contract`. Ordinary source records keep their addresses; extra
flags use compiler-private bands. Each parent's entire record set feeds the same decoder.
Distinct parents get distinct workspace, repeated parents share a job, and unmatched
extract/decode scopes are refused. The common implementation profile must bind the exact
signed code. Source rounds remain literal in this opt-in production path.

The limited-bandwidth example exposed a maintenance undercharge: its 21 records were
scheduled into a 40 ns decoder window (525 bits/us) even with a 500 bits/us declaration.
The shared `coupled_decode_shape` now adds a 42 ns input phase before the 40 ns computation.
It handles source and maintenance decoders together; it does not split a coupled decode.

Actual artifacts live in `Examples/ContractedExtraction/Addressed*`. The normal trace has
a 76-qubit peak, 21 final data qubits, and three extraction jobs each with 24 workspace
qubits and 21 records. `AddressedLimited.sysprog` exercises the corrected bandwidth rule.
The profile remains illustrative. Concrete surgery checks are not covered by an FT claim.
The source QEC bands describe its original check interface; the augmented footprint is
explicit in the system file. Structural source coverage for general parameter environments
remains R2/R3 work.

Validation evidence is in `compiler/_scratch/addressed-*.log`: native source-address,
parent-alias, decoder-transfer and scope controls; all 33 corpus sources (28 unchanged
positive artifacts, five preserved negative controls); and the final targeted Lean build.
The review script now regenerates and checks all five addressed files before their audit.

`addressed-complete-lean.log` is the final successful targeted build (3,778 jobs), covering
both production audits and all new `#verify_clean` checks. It supersedes earlier audit
development logs with a field-name error and missing type annotation in the negative control.
The final old-maintenance mutation is rejected as required. No root Lean build or complete
review-script execution is claimed.

`addressed-suite.log` records the successful complete native regression run after the fix.
`addressed-corpus.log` records 33 compiled sources, zero refusals, 28 identical positive
artifacts and five preserved negative controls. Fresh export/hash comparison also passed
for all five addressed artifacts, as did review-script parsing and scoped whitespace checks.
