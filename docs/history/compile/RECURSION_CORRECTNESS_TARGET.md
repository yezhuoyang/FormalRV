# Correctness target derived from the OCaml recursion path

## Scope update: resource induction, not global quantum replay (2026-09-17)

Follow [the resource-first completion plan](../FormalRV/Compile/COMPLETION_PLAN.md).
The active recursive obligation is: source-call multiplicity and local demand are sufficient;
actual child frames are disjoint and contained; substitutions preserve those bounds; recursive
rank decreases; and the composed bound covers the emitted work, including the rank-zero case.
Final cursor equality alone is not enough. Existing numerical/rank theorems and counterexamples
remain useful and should be reused. The remaining work must connect actual placements to the
resource theorem, without requiring a full quantum-execution receipt first.

Exact recursive quantum histories and the old whole-file semantic completion requirements
described later in this document are deferred under the user's revised scope. Retain record
and port checks wherever they affect control, operand identity, lifetime or resource demand.
Do not treat deferral as proof that the old M5 is complete.

Scope: `Recursive_contract.analyze`, `Recursive_contract.solve`, and their actual caller
`Rules1.lower_pass`. This is a target specification, not a claim of a completed Lean proof.

## Finish line and acceptance boundary

The required compiler claim is soundness of accepted compilation, not a theorem that every
syntactically valid source program must be accepted. Language coverage is a separate engineering
question. Universal acceptance is not a prerequisite for this numerical correctness target.

Do not identify acceptance with "a .qec file was written": `bin/export_lean.ml` deliberately exports
data, while `bin/prepare_qec.ml` additionally rejects lost operations, unprepared ancillas and
unresolved producers. A final whole-compiler theorem must name its entry point and actual checks.
For this checkpoint, acceptance means precisely `analyze` returns a contract and `solve` returns
resource expressions without refusal; this alone does not certify a whole QEC file.

## The implementation and the obligations it creates

| OCaml operation | Required property | Existing evidence / remaining connection |
| --- | --- | --- |
| `infer_rank` and `analyze.visit` | Every executed self edge decreases the inferred rank; the call is under a positive rank branch and binders do not shadow it. The rank may occupy ANY formal position. | Native controls pass. `ReportedTargetConstruction` and `ReportedSourceConstruction` construct target decoding/source readiness at any rank position for report-admitted calls, with raw second-position and actual Lookup proofs. Source tests/arguments may normalize to their reported forms. Source-history/operation correspondence remains separate. |
| `child_count` | Immediate self-call visits are bounded by the returned multiplicity, including constant loop trips. Saturation at three must stay on the solver's refusal path. | `ReportedSourceMultiplicity` connects the existing `SelfCallMultiplicity` proof to the actual source gadget and numerical report. `export_recursion` emits this gate automatically. The shared counter checks constant spans, including common symbolic endpoints; broader accepted-output coverage remains separate. |
| `solve_report` | For each resource coordinate, the returned expression evaluates to local_cost * nodes(children, rank), and full callee entry preserves local_cost. | `RecursiveResourceCheck` checks actual OCaml reports; universal numerical theorems now apply to fresh RecursiveLoop and Lookup reports. Admission, probe adequacy and exporter association remain separate. |
| `lower_pass` probe and final layout | The zero-self-width probe bounds local ACTIVE consumption. Final emission places active child allocations inside sufficient, disjoint resource regions using the solved self-call summary. | Final cursor agreement with the solved frame is now checked for actual Lookup and recursive regression output. The per-operation placement and source-history correspondence remain open. |

Here nodes(k,0)=1 and nodes(k,d+1)=1+k*nodes(k,d). The four coordinates are physical ancillas,
logical ancillas, syndrome storage and outcome storage; they remain separate namespaces.
The algebraic statement uses natural parameter values. OCaml evaluation may refuse overflow or
invalid divisors; agreement must account for those conditions instead of assuming machine integers
and Lean naturals are interchangeable. The formal-substitution claim must not silently stand in for complete callee entry: generated
base bindings, ambient scalars, arrays and lexical capture must also be accounted for when
relating an actual probed local-cost expression to a child environment. The solver alone does
not check that every free variable of an arbitrary supplied cost survives that full entry.

## Statements the actual code does NOT justify

- The inferred rank is the first parameter. It need not be.
- The final emitted header always equals active consumption. Parameter branches may reserve both
  arms. However, unreachable self calls MUST reserve zero at rank zero: the old header-9/cost-3
  example was related to a real defect when operations followed the recursive branch. That
  example now has header 3. Conservative totals alone do not establish safe active placement.
- Decoder success proves resource separation or source equivalence. The archived overlapping
  QEC decodes successfully.
- Any source program with recursive output consumption is supported. `Rules1.recursive_stub`
  explicitly marks recursive record/ancilla escapes unsupported. Do not require a new compiler
  for those rejected cases to prove this implementation correct. Accepted programs still need
  the intended source-visible output correspondence; refusal is not permission to omit it.

## Remaining recursive integration: follow the native stub

`Rules1.recursive_stub` specifies the native recursive call boundary: solved resource
widths plus namespace-wide opaque record/port effects. It does not export an exact recursive
write history. `SymbolicPorts.Represents` already permits arbitrary writes behind `.barrier none`,
and `OpaqueRecords` proves the corresponding selector barriers. The common
`RecursiveRecordSummary.Summary` now has `.barrier registers`, representing an arbitrary finite
ordered history whose writes stay within those namespaces. Substitution, environment transport,
loop masking, disjointness and the common symbolic selector support it. Later definite writes
can restore a binding; guarded or different-slot writes cannot expose an older writer.
`RecursiveReturnHistory.inferred` derives the corresponding common record extension from
sparse replay and source effect inference, without an exact-history premise from the caller.
The replay premise itself still has to be constructed for the recursive body.

The stub is now a pure named function used by BOTH passes, taking the admitted opaque
recursion contract, family names, source effects and four separate widths. Name/formal
accessors preserve the contract's association with its analyzed gadget. The probe passes
four zero widths; the final pass passes `report.solved` directly. This replaces the local
closure that assigned one width four times and subsequently overwrote its fields. Native
tests cover every effect combination at both rank positions, actual call advancement in all
four namespaces and emitted file round trips. This is a behavior-preserving refactor, not
an OCaml refinement theorem or a new native bug fix.

The joint `RecursiveStubReturn.certified` adapter proves the record extension and scoped
port relation for the SAME predecessor cursor on each output branch. Separate existential
histories cannot simply be conjoined: their predecessor witnesses might differ. The adapter
follows the executable replay plan, including reservations and guarded exits, and reuses
the existing atom/sequence histories. A checked source-effect table is sufficient; a new
effect inference or exact native recursive export is not required. Its seven generic
verification gates and the raw CCZ example's joint return gate pass in
`recursive-stub-lean.log` (3,945 jobs including ten example gates). The example remains finite
at depths 0–2; this adapter still requires the body's replay receipt.

Validation of the extraction: `recursive-stub-native.log` passes all 16 parsed effect/rank
combinations and 320 cursor checks. `recursive-stub-suite.log` passes the full native suite,
including 7,560 recursive traces, 30 mixed-record traces and the signed-code controls.
`recursive-stub-corpus.log` regenerates 31 sources, preserving all 26 positive QEC artifacts
and five negative controls. `recursive-stub-fresh.log` confirms the actual recursive CCZ
fixture's exported AST and QEC are byte-identical to the artifacts checked by Lean. Scoped
whitespace and handwritten proof-width checks pass. No full root Lean build is claimed.

`RecursivePortReturnHistory.inferred` now supplies the matching scoped preparation history.
Its `certified` variant works directly from the executable sparse checker's receipt. Actual
preparations supply finite span writes (three for CCZ); skipped guards and reservation gaps
supply no port writes. When the inferred preparation effect is absent, the incoming active
map is preserved. Thus neither the record nor the preparation return needs an invented exact
native export. Construction of the recursive body's replay remains the prerequisite.

The new `RecursivePortRewrite.qppm` fixture combines recursion, CCZ delivery, a guarded T
overwrite of its middle source port, and definite CCZ restoration before measuring its third
port. Its native QEC exposed a missing raw-reader case: `ArtifactRead` rejected the explicit
`skip` printed for an empty parameter branch. The reader now recognizes that program node,
while rejecting `skip garbage`. This is a Lean reader coverage defect, not a native trace
miscompilation. `RecursivePortReturnChecks` reads the actual source/QEC bytes, constructs replay
at depths 0–2, checks all three final ports on every represented guard branch, and derives the
scoped return history from those generated receipts. These finite examples do not replace the
uniform recursive body proof.

Validation: `recursive-port-integration.log` passes the targeted Lean build (4,255 jobs),
including all 11 port-history gates, nine new example/reader gates, the existing raw quantum
parameter-gap client, reported recursive targets and signed-code controls. No unfinished proof
or new axiom is introduced. `recursive-port-native.log` passes 15 new preparation-return cases,
round trips of accepted QEC, and the existing effect/record controls. The actual recursive
rewrite fixture passes depths 0–3 with three outcome streams alongside the existing replay
matrix (`recursive-port-replay.log`). Fresh AST and QEC exports match their saved artifacts
byte for byte (`recursive-port-fresh.log`). The review script includes regeneration, freshness,
native replay and direct raw-file checks; syntax and scoped whitespace checks pass. No full
root build or complete review-script run is claimed.

The other part is the recursive knot: `CommonCallBackend.ranked` bounds static construction
depth, so it cannot construct a genuinely self-recursive body. A finite checked open body must
use the actual native stub contract; its semantic proof can then close self calls by the
already checked decreasing rank. The branch proof must require child correctness only on
executed branches, including the rank-zero base case. The exit criterion remains a common
source-replay/emitted-operation receipt for the actual body at every parameter, followed by
the existing whole-file quantum theorem. Source readiness, target decoding, multiplicity and
final cursor agreement do not substitute for this receipt.

The native finite open body is now available as opt-in `Rules1.lowering_plan` data from the
actual successful lowering pass. It retains entry/exit bindings and counters, loop pitches,
and the exact `lowered` summary selected at each call. No self-call body is unfolded and no
complete callee proof is required to produce this data. Source/target bodies are linked by
`NativeLoweringPlan.checkRoots`; this gate does not validate intermediate states or quantum
behavior. The corresponding `export_plan` artifacts retain private metadata that ordinary
QEC printing omits. Recursive closure must now validate and compose this concrete plan,
rather than rediscover its decisions in the separate Lean compiler. This changes the input
available to the verifier; the general replay-construction obligation is still open.

Validation of this extraction passes in `lowering-plan-lean-final.log` (4,063 build jobs).
The recursive CCZ fixture links the independently read source and target bytes, checks the
finite self-call summary, proves its four resource widths for every natural rank, and checks
the guarded port's reserved endpoint versus active bindings. Negative controls reject missing
or duplicate roots and a changed emitted body. Native capture tests cover forward retries,
failed-subtree isolation and witness-independent finite plans; fresh artifacts and ordinary
exporter output are unchanged (`lowering-plan-fresh.log`). This is not a proof of the remaining
semantic transitions. The audit also reproduced a review-script error: passing four filenames
to a single Lean command prevents their checks from running. The script now runs them singly,
including the new plan checks (`review-multifile-before.log` records the original failure).
All five corrected direct invocations pass (`review-multifile-fixed.log`), including independent
artifact rereads. No full root build or complete example-review-script run is claimed.
The final full native suite passes (`lowering-plan-suite-final.log`), including 7,560 recursive
traces, 30 mixed-record traces and 6,256 signed-code controls. The corpus still preserves all
26 positive artifacts and five negative controls (`lowering-plan-corpus.log`).

`RecursiveReturnChecks` independently reads the actual `RecursivePortPreservation.qppm` source
and checks its inferred C barrier, untouched M namespace, definite/guarded rewrites, empty and
nonempty loop controls, and admission by the existing call-return certificate. Its return
theorem is uniform in context and expansion depth but assumes replay; it is not a claim of
whole-file recursive correctness. Native tests add ten parsed C/M refusal/acceptance controls
and 30 mixed-namespace recursive traces with guarded writes followed by definite rewrites.
No new native defect was found by these controls.

Validation: `opaque-return-final.log` completes the targeted Lean build (4,136 jobs), including
all eight history theorems, 12 actual-source/selector checks, `CommonCallBackend` and record
masking. No unfinished proof or new axiom is introduced. `opaque-return-native.log` passes
the ten new controls and existing source-effect checks. `opaque-return-replay.log` passes
7,560 existing traces, the 30 new traces and actual Lookup at depths 0–3 with three outcome
streams. `opaque-return-corpus.log` preserves all 26 positive artifacts and five negative
controls; `opaque-return-fresh.log` confirms regenerated recursive-example QEC is byte-identical.
The review script registers the new target and direct source-file reread; its syntax and scoped
whitespace checks pass. This is not a full root build or a complete review-script run.

## Solver boundary and tests

The contract is opaque and stores its own gadget name and formal/actual associations. `solve`
accepts only that contract and the resource costs, so callers cannot supply a different gadget's
parameter list. `Rules1.lower_pass` is the production caller and uses this exact interface.

The native regression directly checks the solver against an independently evaluated recurrence
for 168 coordinate/environment cases, covering unary/binary calls, zero/nonzero costs and a rank
in the second formal. It also compiles the parsed changing-cost fixture after making its calls
stationary, retains both calls, and checks the conservative base-case header. Existing wrong-edge,
shadowing, positivity and changing-cost refusals remain tested. These finite tests are not a
universal proof.

`Rules1.lower_pass` now retains the exact report used to solve each successfully lowered recursive
gadget. `bin/export_recursion.ml` exports these reports, including all four resource coordinates,
formal/actual bindings and original source text. `RecursiveResourceCheck` validates their formula,
rank decrement, cost invariance and freedom from hidden base names. Its theorems quantify over
every natural environment and all five base bindings. Both real example reports pass; five
mutations reject wrong formulas, rank/arity errors, hidden-base capture and changing costs.

The source-text freshness proofs and regeneration checks do not prove the OCaml parser/exporter.
The probe-to-active-layout connection remains an explicit remaining obligation. The numerical
certificate alone must never be described as a whole-file compiler-correctness certificate.

## New emitted-layout counterexample and correction

`RecursiveTrailingCost.qppm` measures after a binary recursive conditional. In the archived actual
output `RecursiveTrailingCostBefore.qec`, rank-zero calls reserve two leaf frames despite never
executing. At depth one the parent and its first leaf both allocate physical qubit 6. The previous
stationary-cost check accepts this input; correct recurrence arithmetic alone does not prevent it.

Self-recursion stubs now mark their caller-scope rank. `Rules1.lower_in` multiplies each of their
four resource reservations by `1 - (1 - rank)`. Admission already requires calls to occur under a
positive-rank parameter branch. Thus the guard changes only unreachable reservations at rank zero;
it preserves all executed calls and the program's loops. Completed ordinary callees have no such
stub marker. `RecursiveResourceCheck.reserve_eval` and `.Certificate.reserved_step` prove the
numerical guard and complete recurrence equation, including rank zero, for every accepted report.

The native `recursive_layout` regression interprets emitted calls/loops and allocation bands,
demonstrates the archived collision, then checks disjointness, frame containment and preservation
of every measurement at depths 0 through 6. A distance-three variant with trailing magic
preparation makes all four resource namespaces nonempty and verifies their zero/positive-rank
reservations independently. The loop-shadowed-cost fixture also confirms that
production alpha-renaming exposes capture before the solver's stationary-cost check.

Validation of the corrected compiler: the full native suite passed
(`compiler/_scratch/recursive-zero-suite.log`, final added test in `recursive-zero-suite-final.log`),
including 168 recurrence comparisons, second-rank
lowering, loop-capture refusal and the new archived-overlap regression. Regeneration updated the
two Lookup QEC programs. A subsequent corpus check compiled all 31 examples, matched all 26
positive artifacts and preserved the five negative controls (`recursive-zero-corpus-final.log`).
Both numerical report fixtures match fresh native exports byte-for-byte
(`recursive-report-freshness.log`).
The focused Lean build of the numerical checker, regenerated recursive fixtures, allocation
checks and their existing call/return/dispatch/Lookup proof clients passed
(`recursive-zero-lean.log`). All new declarations passed `#verify_clean`; no admitted proof or
native-evaluation axiom was introduced. This establishes the stated numerical and regression
claims, not the remaining general source-to-emitted-layout or whole-file quantum theorem.

## Final cursor connection

`Rules1.compile.recursion_layouts` captures each successful recursive gadget's four final cursors
from the same lowered entry that supplies the emitted body and resource declaration. The exporter
now includes those values, rather than only the solver's proposed formula. The independent Lean
`checkLayout` checks their coordinate count and recurrence equation; its certificate proves
`finish.map env.eval = rows.map (fun row => env.eval row.solved)` for every environment.

Lookup initially failed syntactic comparison because it emits equivalent sums in a different
order. `sumAgreement_eval` proves the needed permutation comparison using the existing index
normalizer. No compiler change or weakened arithmetic claim was needed. The actual Lookup,
RecursiveLoop and RecursiveTrailingCost cursor reports now pass. Kernel-checked mutations reject
the former unguarded recursion reservation, omitted coordinates and shifted final cursors.

The compiler no longer falls back to zero-width self calls after a failed resource probe. The
failed pass records its refusal and may retry when a forward callee becomes available. The native
regression checks both phases. This removes a dangerous fallback, not a newly demonstrated
miscompilation in the current accepted examples. The two ascending-loop constructors also share
one allocation implementation, eliminating a duplicated control case without changing the QEC.

This closes the **final cursor versus solved frame** check. It does not establish that every
individual emitted operation lies within that frame, or that its source-visible records and
ancilla bindings agree through recursive calls. Those are the remaining M5 composition work;
production certificate packaging and parser/exporter refinement belong to the later milestones.
Do not re-prove the stationary recurrence or use a final-cursor certificate as a replacement for
the outstanding operation-placement/source-replay construction.

## Actual operation replay and shared placement implementation

`test/recursive_replay.ml` now independently executes the source and emitted control trees. It
compares preparation species, resolved Pauli operands, operation order and the measurement
producer selected by each runtime guard. Source record/ancilla slots and emitted parity
bands/logical blocks use separate maps. During actual target calls it checks every visited
allocation against that recursive frame and checks disjointness in all four namespaces,
including the physical workspace declared by parent syndrome extraction.

The regression covers 1,440 generated executions: unary/binary recursion, ascending and
descending recursive-call loops, local operations before/after/both sides of calls, nested local
loops with empty and nonempty ranges, embeddings, nonzero caller bases, and three deterministic
measurement-outcome streams. The actual Lookup source is also replayed at depths 0 through 3
with disjoint data regions and a nonconstant binary table (depth zero is a separate leaf-boundary
test, outside the public Lookup specification's positive-depth precondition).

Three mutations preserve the final counters and headers but alter an intermediate allocation,
magic destination or outcome selector. All are detected. These are deliberate negative controls,
not newly discovered compiler bugs. The new valid cases have not exposed another miscompilation.
This is finite operational regression evidence, not a universal Lean or quantum-instrument proof.

`lib/resource_frame.ml` now owns the pure four-coordinate loop placement/cursor advance and call
reservation rules used by `Rules1.lower_in`. Both loop directions use the same operation; source
execution order and returned source bindings remain in their existing lowering arms. This reduces
the actual implementation that the outstanding placement proof must cover. In particular, it
removes independent per-arm cursor updates that previously allowed a logical-ancilla advance to
be omitted. The existing numerical Lean theorems are retained; no parallel compiler model or
assumed source-history derivation was added. M5 remains open at the stated uniform placement and
source-history construction boundary.

Earlier cursor validation: the focused Lean build and all new proof gates passed
(`recursive-cursor-checks-final.log`). The full native suite passed after the probe and ascending
loop refactors (`recursive-cursor-suite-final.log`). Fresh native exports match all three cursor
fixtures byte-for-byte (`recursive-cursor-freshness.log`), and the final corpus check compiles all
31 examples with zero differing positive artifacts (`recursive-cursor-corpus-final.log`).

Placement-extraction validation: the full native suite passes (`resource-frame-suite.log`),
as do the generated replay cases, mutation controls and actual Lookup runs
(`resource-frame-lookup-final.log`). Regeneration compiles 31 examples, matches all 26 positive
QEC artifacts and preserves five negative controls (`resource-frame-corpus.log`). Fresh exports
of all three recursion reports are byte-identical to the existing Lean fixtures.
The focused `RecursiveCursorChecks` Lean build also passes, including every existing proof gate
(`resource-frame-lean.log`, 4,054 jobs). No new universal theorem was added in this extraction.

## Complete allocation observations in replay transport

The actual FourTwo `SharedParent.qppm` export exposed an omission in Lean's decoded replay
comparison: its footprint did not include the parent syndrome ancilla band. Moving only that
band from `[5,13)` to `[17,25)` preserves local protocol validity and every former compatibility
observation, but exceeds the file's physical capacity of 17. `ParentFootprintChecks` proves this
counterexample in the kernel. The whole-file resource check already rejects the changed band;
this is a replay-contract defect, not a demonstrated accepted OCaml miscompilation.

`TargetReplayTransport.footprint` now includes parent ancillas and the raw merged-output band.
`AtomCompatible.allocations` proves equality of all four allocation lists. The existing
normalization, environment and relocation clients satisfy the stronger contract.
`ReplayAllocationTransport.emitted` constructs the compared target decoding from the original
decoding and proves complete allocation preservation. `.emitted_file_check` consequently
preserves the whole-file resource-check result with the same file declarations. These results
apply uniformly to the retained control syntax supported by the existing comparison; they do
not require a separately supplied candidate decoding or candidate layout.

M5 remains open: accepted lowering must still construct the original per-operation placement
windows and source-visible record/port histories. The transport theorem preserves an established
layout; it does not supply either missing construction. Certificate packaging and parser/exporter
refinement remain later milestones.

Validation: the affected Lean modules and recursive/example proof clients pass all proof gates
(`parent-footprint-regression.log`, 4,211 jobs). A fresh native SharedParent export is byte-identical
to its Lean fixture. The 1,440 native replay cases and actual Lookup runs pass, including a fourth
mutation that moves parent syndrome ancillas (`parent-footprint-replay.log`). The test interpreter
also now uses conjunction for selector lists, matching retained-guard semantics. The corpus
compiles 31 examples, matches all 26 positive artifacts and preserves five negative controls
(`parent-footprint-corpus.log`). No production OCaml change was needed for this checkpoint.

## Local plans used by the production compiler

`lib/local_plan.ml` now generates measurement instructions, reserved cursor endpoints and the
source destination's parity selector from one abstract plan. Parent extraction bands remain
exact, while symbolic-alias reservations retain their existing upper bound. The preparation
plan likewise generates allocation, explicit T/CCZ/Y+ state delivery, cursor advance and ordered
source-port bindings together. CCZ still creates three separately addressable blocks. Rules1
performs source lookup/admission and installs these results; it no longer assembles the same
local bands and binding destinations independently. Existing mutable leaf allocators are removed.

This completes the local-plan extraction step in the compiler-first refactor. The remaining
universal M5 obligations are unchanged: derive original placement windows and source histories
through accepted control/call lowering. No new parallel Lean compiler or unproved semantic
assumption is introduced by this extraction.

The independent recursive replay test now covers all three preparation species (4,320 cases),
including differently addressed CCZ ports. Its target interpreter now requires the merge helper
to have been explicitly prepared in |+> on its allocated band. A fifth intermediate corruption
control moves that preparation. These strengthen the regression harness; they are not a newly
discovered production miscompilation or a universal quantum proof.

Validation: the full native suite passes after the final integration
(`local-plan-suite-final.log`), as do all 4,320 replay cases, five corruption controls and actual
Lookup runs (`local-plan-replay-final.log`). The corpus compiles 31 examples, leaves all 26
positive QEC artifacts unchanged and preserves the five negative controls (`local-plan-corpus.log`).
Fresh native SharedParent, PortOverwrite and RecursiveLoop Lean exports, and the latter's QEC,
match their maintained fixtures byte-for-byte. The existing local-resource, shared-parent,
recursive-cursor and preparation proof clients pass (`local-plan-lean.log`, 4,058 jobs;
`local-plan-preparation-lean.log`, 3,658 jobs). No new theorem or completeness claim is made.

## Recursive calls that preserve prepared ports

The extracted path exposed an unnecessary rejection in recursive return handling: `stub.lamap`
always carried an unknown-preparation barrier, even when checked source effects said the gadget
could not prepare a port. `RecursivePortPreservation.qppm` prepares a caller T port, recursively
measures only data, then measures that same port. Before the fix it was refused as requiring
a fixed-point port-binding analysis (`recursive-port-before.log`). The stub now inserts the
barrier only when the inferred preparation effect is true. Record barriers keep their existing
per-namespace rule. Unknown effects still conservatively include preparation.

`EffectPortReturn.inferred_lookup` proves that a successful lookup through this return rule names
the same prepared port on every exit branch of a finite source-composition derivation. Effects
are inferred and checked internally; no recursive port history is an input. The actual exported
fixture has kernel-checked effect, lookup, emitted-operand and initial-preparation checks, plus
`preserved_after_call` for every finite call derivation. The native negative control adds a real
recursive preparation and requires the stale caller-port use to be refused.

This closes the no-preparation recursive return case, not M5. The theorem still consumes the
call's source-composition derivation. Constructing those derivations, their placement windows
and the remaining source bindings from accepted whole-program lowering is still outstanding.

Validation: the full native suite passes (`recursive-port-suite.log`), as do the strengthened
effect controls (`recursive-port-controls-final.log`). Source/QEC replay passes all 4,320
generated cases and both Lookup and RecursivePortPreservation at depths 0 through 3 under three
outcome streams (`recursive-port-lookup.log`, `recursive-port-replay.log`). The corpus still has
26 unchanged positive artifacts and five preserved negative controls (`recursive-port-corpus.log`).
All new Lean proof gates pass (`recursive-port-example-lean.log`, 3,727 jobs). The review script
now regenerates and freshness-checks this fixture and runs its proof and replay checks.

## Checked measurement arithmetic and generated recursive receipts

Reviewing the production local plan exposed two accepted overflow cases on 64-bit OCaml:

- Eight parent checks times `d = max_int / 4 + 1` wrapped the syndrome width to zero.
- Four symbolic parents times the per-parent width at `d = max_int / 16 + 1` wrapped
  the reservation to zero, although a single parent's width was representable.

These are structurally valid declared stabilizer blocks with extreme round counts; no claim
about their physical distance is needed. Before-fix native failures are recorded in
`measurement-arithmetic-before.log` and `measurement-reservation-before.log`. `Code.syndrome_width`
and the local plan's reservation/check/outcome products now use `Gexpr.checked_mul`. The test
requires the specific multiplication-overflow refusal and retains ordinary, symbolic-parent
and large representable positive controls. `MachineResourceProduct.exact_bound` and `no_wrap`
prove the arithmetic guard's natural bound and word-residue agreement; numerical Lean controls
cover both failures. They do not assert a verified OCaml runtime.

`RecursivePortConstruction` supplies no call derivation: the actual exported complete program
generates its source and target receipts at depths 0–3. It also checks all four resource
namespaces and the final prepared port/latest record writers. This is finite example coverage,
not a proof that every accepted lowering constructs these receipts. The universal source-history
and operation-placement constructions remain M5's outstanding obligations.

Validation: `measurement-arithmetic-suite.log` records the passing full native suite, including
4,320 recursive replay cases; `measurement-arithmetic-final.log` records the focused arithmetic
controls. `measurement-arithmetic-corpus.log` records 31 compiled examples, 26 unchanged positive
QEC artifacts, five preserved negative controls and no writes.

All five arithmetic proof gates pass (`recursive-construction-lean.log`), and all nine final
recursive-instance/control gates pass (`recursive-construction-final.log`). The controls preserve
local protocol validity while introducing inter-operation overlap or a wrong prepared port;
the allocation and source-match checks respectively reject them. A misplaced helper-plus
preparation is also rejected. These controls reuse the actual exported protocol fields.

## Capture-free returned records

`CallBinderCapture.qppm` is a small accepted program where `fill(i)` returns measurements from
its own loop named `i`. Previously call instantiation inserted caller `i` into the exported band;
subsequent trip selection replaced both the bound trip and the caller expression. At caller
iteration 1, `when c[0]` read `[22,24)` (the earlier `m[0]`) instead of `[28,30)`.
The independent source/target replay failed before the fix (`call-binder-before.log`).

`Rules1.protect_export_binder` renames the bound source index and band before call substitution
when an incoming actual or record base mentions the binder. Bounds remain in the outer scope.
Freshness excludes template fields, bounds, formal keys, actuals and the caller record base.
This changes export metadata only and preserves parametric loops and gadget calls.

`ReturnedRecordBinder` proves the general endpoint substitution rule, including preservation
of caller actuals and record offsets. Its freshness conditions expose precisely the premise
violated by the old implementation. The OCaml fresh-name search is independently tested; this
is not a theorem about OCaml execution. `CallBinderCaptureChecks` checks identical source ASTs,
rejects the preserved old native output, constructs the corrected source/target match, proves
the concrete wrong writer, and checks source/target text freshness. Both outputs pass independent
allocation checks, so allocation checking alone cannot catch this defect. The frozen `Before`
artifact must never be regenerated by the corrected compiler.

Native validation: 1,440 generated placements exercise capture through arguments, caller bases,
and wrapper calls, plus noncolliding binders and adversarial fresh names. All pass, as do the
4,320 independent replay cases and actual fixture replay (`call-export-controls.log`,
`call-binder-fixed.log`). The full native suite passes (`call-binder-suite.log`); the Lean
before/after example gates pass (`call-binder-lean.log`). All five general substitution gates
pass (`returned-record-final.log`). The corpus preserves all 26 positive artifacts byte-for-byte
and five negative controls (`call-binder-corpus.log`); fresh native fixture exports match both
maintained files. The regular review script now exports,
freshness-checks and verifies this fixture. Universal source-history and per-operation allocation
construction from accepted lowering remain the M5 finish line.

## Generated operation-allocation derivations

`ReservationProducer.certify` checks the monotone placement contract of the production
`Resource_frame` and `Local_plan` modules directly on decoded emitted operations. At each atom
it computes the next frontier from the maximum actual endpoint in each of the four namespaces,
checks ordered/in-range/disjoint local bands, and composes the resulting allocation derivations.
It retains the entire reservation of guarded bodies. Unused pitch/header gaps are allowed;
the derived frontier need not equal a declared reservation total.

`ReservationProducer.complete` proves acceptance for every existing monotone allocation
derivation, including sequences and guards, without requiring its intermediate boundaries as
algorithm inputs. The certificate's window theorem supplies the existing whole-file band checks.
`ConstructedTraversal.certifyAllocated` pairs this with the existing source/emission construction.
`ConstructedQuantumCoverage.complete_allocated` removes the separately supplied allocation
derivation from quantum coverage; initial allocation, capacity, source/code and physical-layout
conditions keep their original meaning.

The actual RecursivePortPreservation export constructs all receipts for depths 0–3. An overlapping
second measurement is rejected both after an ordinary measurement and after a guarded one.
These reuse the actual locally valid protocol fields. `AutomaticQuantumCoverage.generated` now
uses the computed allocation certificate in its existing guarded-loop quantum example instead
of invoking `tree_reservations`. Existing theorem signatures and quantum conclusions are unchanged.

This change does not alter OCaml or add another compiler model. It closes an explicit certificate
input, not universal acceptance of the emitted allocator across every admissible parameter
valuation. That acceptance, source-history coverage and the raw-file production connection still
need completion before M5–M8 can be marked done.

## Duplicate declarations and dependency-order selection

The actual `DuplicateGadget.qppm` regression defines `choose` twice. The first definition calls
a later `helper` that measures Z; the second measures X immediately. Source execution uses the
first matching declaration. `lower_pass` previously skipped the not-yet-ready first definition,
accepted the second, and never returned to the first once that name existed in the lowered table.
The resulting accepted QEC measured X instead of Z. Independent replay reproduced the mismatch
(`duplicate-gadget-before.log`); the exact old native ASTs/text are frozen in
`DuplicateGadgetBefore.lean` and `.qec`.

The source parser now refuses duplicate gadget declarations by name and line. `Rules1.compile`
and `lower_env_of` also check names, covering AST callers that bypass parsing. The common AST
helper checks uniqueness before dependency-order lowering or effect inference can select a
different definition. Native controls cover both entry points, three declaration orders and two
positive forward/reverse dependency orders. `DuplicateGadgetChecks` checks the actual duplicate
source names, source/target text freshness and independent rejection of the old compilation.
The frozen invalid input/output is never regenerated with the corrected compiler.

Validation: all new producer/completeness gates pass (`reservation-producer-complete.log`),
as do the recursive allocation and overlap gates (`allocated-example.log`). The existing
guarded-loop quantum execution theorem passes with computed resources; the final build also
checks the duplicate-declaration counterexample (`duplicate-gadget-lean.log`, 3,960 jobs).
The full native suite passes (`duplicate-gadget-suite.log`), with the final strengthened
declaration-order controls in `duplicate-gadget-controls-final.log`. Corpus regeneration checks
31 sources, leaves all 26 positive artifacts unchanged and preserves all five negative controls
without writes (`duplicate-gadget-corpus.log`). No new assumption or decision oracle was added.

## Independent source-call reading and explicit placement refusal

The independent `ArtifactRead` reader previously handled QEC calls but could not read QPPM
gadget declarations or calls. Its source reader now preserves declaration order, formal names,
arguments, and identity/shift placement, and rejects duplicate gadget declarations. Malformed
argument separators and trailing placement text are rejected rather than dropped.
`ArtifactTraversal.certify` reads both files itself and invokes the existing combined
source/emission/allocation construction; it takes no exported OCaml AST argument. This remains
structural/allocation evidence, with quantum code/layout checks supplied by the existing quantum
endpoint. It does not yet cover every source surface form or prove universal OCaml acceptance.

Following the actual call parser exposed silent identity fallback: `touch() @ shfit(1)`,
`@ reverse()` and even `@ id(1)` were accepted as identity. The older Lean file parser had the
same fallback and additionally discarded shift-expression parsing failures. Both parsers now
refuse unknown or malformed placements. The older Lean reader also rejects duplicate gadget
names. Existing `shift(e)` syntax is retained in the parsed source; production R1 still explicitly
refuses a nonidentity call map, so parser preservation does not claim new lowering coverage.

The native controls exercise seven malformed placements and four preserved maps. The full
native suite passes (`call-placement-suite.log`), and the corpus check preserves all 26 positive
artifacts and five negative controls without writes (`call-placement-corpus.log`).
The kernel regression uses the actual CallBinderCapture source and its correct/broken QEC
texts, rather than replacing the compiler's output with a hand-constructed circuit.

The final direct Lean gate passes (`artifact-call-final.log`): all three parsing equations,
corrected raw-file acceptance, preserved wrong-record rejection, duplicate-declaration refusal,
malformed-map refusal and shift preservation are kernel-checked with only standard axioms.
`ArtifactTraversal.certify_isSome` proves the general connection to the existing combined
certificate (`artifact-traversal-acceptance2.log`). Reflected parsed targets are ordinary data
candidates, never an oracle for those equations. The older parser also passes its runtime
compatibility controls (`call-placement-lean-test.log`). This call regression does not establish
universal compiler acceptance or whole-file quantum correctness.

The affected Lean build passes (3,980 jobs, `call-boundary-build.log`), including the new raw-call
proofs, existing raw-reader mutation controls, the allocated quantum endpoint example and the
older source parser. The review script parses and registers both new regression files; the
whole root build and full review script were not rerun at this checkpoint.

## Raw control-flow and rotation coverage

`ArtifactRead` now reads parameter branches and optional else arms, negated zero/nonzero/bit
tests, descending and head-first loops, shifted blocks, `skip`, and inverse declarations/calls.
The inverse spellings come from the actual Grover example. `ArtifactControlRead` kernel-checks
exact raw-source associations with the native RecursivePortPreservation, ControlNames,
DescendingCall and EmbeddedScope exports. No parameter valuation is used in these equalities.
Empty/orphan else clauses are rejected. This is parsing coverage, not a new OCaml bug.
Inverse-name reading is shared with the QEC call/declaration reader. Empty target call arguments
are rejected instead of being removed by the generic comma splitter.

The same reader now preserves source and target `ppmrot` signs, symbolic exponents, factors,
magic counts, ancillary/classical bands and target rounds/commutation fields. It independently
reads RotationContext's actual files. `ArtifactRotationRead` reuses the existing symbolic body
comparison and proves raw-target decoding for every context, rather than checking finitely many
exponents. A subtraction inside the exponent does not change the angle's sign. The direct gates
pass in `artifact-control-examples.log` and `artifact-rotation-example.log`, with only standard
axioms. Whole-file quantum correctness and the general recursive source-history construction
remain separate, open obligations; this checkpoint does not close M5.

## Data-family separation at the native entry point

The quantum endpoint explicitly requires `environment.dataFamily ≠ "LogicalAncilla"`.
Reviewing that premise against `Rules1.compile` exposed an unchecked public API configuration:
`~fam:"LogicalAncilla"` made the data and magic-state family declarations identical. The
actual before-fix run (`reserved-family-before.log`) reported zero refusals, unresolved producers
and lost operations, then allocated a T state at `LogicalAncilla[0]` and used that same block for
the source data measurement. This configuration cannot preserve independent data and ancillas.

`Rules1.compile` now refuses the reserved family name before lowering. The regression checks
that refusal and preservation of the actual measurement operand for both default `LogicData`
and custom `CustomData` names. The CLI's default family was unaffected. This is a concrete
OCaml admission fix motivated by an existing proof premise, not an additional quantum axiom
or a new proof of literal OCaml execution.

The full native suite passes after this fix (`data-family-suite-final.log`), including both
distinct-family positive controls. Corpus regeneration checks all 31 sources with no refusals,
leaves all 26 positive artifacts unchanged and preserves all five negative controls without
writes (`data-family-corpus.log`).

The final affected reader build also passes (4,251 jobs,
`artifact-control-build-final.log`). This includes the shared inverse-name and empty-argument
controls, both new raw-reader modules and the existing raw-call/reader controls.

## Uniform replay of the raw rotation example

`ArtifactRotationRead.certified_from_empty` now proves source-to-emitted-target sparse replay
for every natural exponent and every source expansion fuel. It uses the existing accepted
`ScopedProgramLowering` receipt, derives initial-state obligations, and transports replay to
the independently parsed native body through `ComparedProgramSyntax`. No intermediate cursor,
guard-branch history or parameter-specific execution is supplied by the caller.
`raw_source_replayed` connects that result to the actual `.qppm` bytes;
`raw_target_replayed` connects the same replay tree to the actual `.qec` bytes for every target
fuel and sufficient syntax budget. Both measurement outcomes are retained by the guard tree.
This extends the prior target-decoding result to source/target correspondence; it does not
claim whole-file quantum correctness or general recursive compiler acceptance.

All ten gates in the extended raw rotation module pass with standard axioms only
(`artifact-rotation-replay-final.log`); no `sorry`, new axiom or native proof oracle is used.
The review script still registers the module, parses successfully, and scoped whitespace
checks pass. The full root build and full review script were not run at this checkpoint.

## Whole-file quantum endpoint from raw text

`ArtifactQuantum.certify` connects `ArtifactRead` directly to `DynamicFileQuantum.certify`.
The returned certificate retains both independently checked parsing equations and the existing
code/encoding, resource, dynamic preparation and execution certificate. `Certificate.correct`
states source and target execution correspondence by reparsing the supplied texts, for all
logical inputs, initial record stores and outcome selections, and every sufficient execution
budget. It introduces no new quantum model or service axiom. The generic module's three proof
gates pass in `artifact-quantum.log`.

This closes the missing raw-file interface to the quantum checker, conditional on acceptance.
It does not close the supported-grammar audit, production CLI integration, the universal
recursive acceptance theorem, or the separate literal OCaml refinement milestone.

`ArtifactQuantumChecks` exercises the actual RotationContext file pair at exponent 3, with
arbitrary logical input states in its execution theorem. Two one-line negative QEC fixtures
change only the prepared physical band or the declared logical Z operator. Both have checked
reader equations and both fail quantum certification, so these are semantic rejections rather
than parser refusals. All six example gates pass in `artifact-quantum-trace3.log`, alongside
the generic module's three gates, using only standard axioms. The example's finite acceptance
check does not replace the separate all-exponent sparse-replay proof or establish universal
quantum acceptance.

The first integrated test run exceeded the intended memory budget and was stopped. Diagnostics
isolated the expensive step to extracting a receipt directly from the raw-character checker
result. The example now constructs its raw-facing receipt from the checked parsed-tree quantum
receipt and the independently proved reader equations. This retains the exact text association
without repeatedly reducing the raw parser during certificate projections. Diagnostic commands
exist only under `_scratch`; the registered proof module contains no debugging writes.

Final validation: `artifact-quantum-final-build.log` passes all 4,241 build jobs, including
all nine expected gates in the two new modules. The example module completes in 68 seconds
with the revised receipt construction. Public imports and the review script include it;
script parsing and scoped formatting/proof-escape checks pass. The full root build and full
review script were not run. No OCaml implementation changed in this endpoint integration;
the earlier native-suite/corpus results remain the most recent native validation.

## Power association changes retained-loop execution

The source-index audit found that `Qppm_parse.parse_pow` split at the last top-level caret,
making `2^3^2` mean 64 rather than the right-associated 512. The definitive arithmetic grammar
specifies right association, and the independent QEC/source-index reader already implements it.
The before-fix native regression fails with `2^3^2 = 64 (expected 512)` (`power-before.log`).
An actual R1 export of `PowerAssociativity.qppm` contains `for 0 <= i < 64:`; that output is
preserved in `PowerAssociativityBefore.qec`. It omits 448 source measurements.

The native parser now splits at the first top-level caret, retaining explicit grouping and
the existing precedence of all other operators. The older shared Lean expression parser
previously refused the unparenthesized power chain; it now uses its existing first-split helper
and no longer strips parentheses from a compound right operand prematurely. No second Lean
splitter was added. Native checks cover nine concrete expressions, a symbolic `a^b^c` tree,
four malformed expressions, one retained 512-trip loop and its 1,024 classical record slots.
They pass in `power-after.log`; the older Lean parser's matching runtime controls pass in
`power-lean-runtime.log`. The affected parser/fixture build passes 3,619 jobs
(`power-parser-build.log`). Full-suite, corpus and independent raw-file proof validation follow
in the final log entry for this change.

Final validation passes: `power-proof-build.log` completes all 3,726 jobs and all ten new
`PowerAssociativity` proof gates. These independently read the actual source, corrected QEC
and preserved wrong QEC; prove symbolic right-power evaluation for arbitrary environments;
and establish source/corrected loop count 512 versus former count 64 without expanding the
loop. The full native suite passes (`power-suite.log`), including the new retained-loop test.
Corpus regeneration passes with 31 compiled sources, zero refusals, all 26 positive outputs
unchanged, all five old negative controls preserved, and zero writes (`power-corpus.log`).
The new counterexample is a separate compiler fixture, not an extra positive corpus member.

Public imports and `ReviewQecExamples.ps1` register the new proof, runtime parser check and
fixture export/regeneration. The script parses; scoped whitespace and proof-escape checks pass.
The full root build and full review script were not run. This closes the exposed arithmetic
miscompilation and its raw-file proof obligation, not M5 or general parser completeness.

## Conditional source indices: compiler-driven parser review (2026-09-16)

Extending the existing independent reader exposed two native source-parser defects:

- `split_factors` split at every X/Y/Z, including letters inside parameter/array names.
  The before-fix regression reports `expected ... in Z data[if` for the valid factor
  `Z data[if Xlimit < Ylimit then 0 else 1]` (`conditional-before.log`). The splitter now
  tracks index/parenthesis depth; adjacent genuine Pauli factors remain separate.
- `parse_ppmrot` split resource bands at every space, rejecting a conditional upper bound.
  The actual exporter refuses `ConditionalRotation.qppm` with `expected ancilla[lo,hi)
  c[lo,hi)` (`conditional-rotation-before.log`). It now reuses the existing top-level splitter
  for band boundaries and commas. These are valid-input rejection bugs, not claimed silent
  quantum miscompilations.

The independent `ArtifactRead` source expression path retains its existing arithmetic reader
and adds total, fuel-bounded conditional parsing. Nested arithmetic/arrays, all three loop
forms, and source rotation exponents/bands use the source expression path. QEC expressions
remain arithmetic and source `tablemax` is still refused. Source rotation delimiters are
recognized outside bracketed indices, so a parameter named `with` does not end an axis.

`ConditionalIndices.qppm` and its actual native `.qec` are independently read in
`ConditionalIndices.lean`. The proof checks the emitted loop bound and measured data qubit
for every variable/array environment, reusing `SourceIndex.sound` and the existing folding
law. It does not enumerate parameter values, expand the loop, or assert whole-file quantum
acceptance from index correspondence. The native test also compiles the conditional rotation
fixture with no lost/refused/unresolved operations. Public imports and the review/regeneration
script include the new raw-file proof and native loop fixture.

Final validation: `conditional-final-lean.log` passes all 4,250 build jobs, including all
16 new clean proof gates and the existing power/control/rotation/raw-file quantum checks.
The last includes both malformed-code and wrong-preparation semantic refusal controls.
`conditional-final-suite.log` passes the full native suite, including both new source fixtures.
`conditional-corpus.log` reports 31 compiled, zero refused, all 26 positive outputs unchanged,
all five negative controls preserved, and zero writes. Scoped whitespace, review-script syntax,
and proof-escape scans pass. The full root build and full review script were not run.

This closes the exposed conditional-index reader gap and both native parser regressions.
It does not close M5's general accepted-lowering completeness obligation, production CLI
coverage, or M8's literal implementation refinement. No new axioms or alternate compiler
semantics were introduced.

## Report-backed uniform target construction (2026-09-16)

`ReportedTargetConstruction` removes the first-formal assumption from target decoding for
checked native recursion reports. Its finite control admission checks the actual emitted
self-call arguments against the report, checks that recursive calls lie in a positive-rank
parameter loop, and forbids rank-shadowing binders. `Certificate.body` reuses the existing
`RecursiveResourceCheck.Certificate.rank_decreases` theorem for full callee entry. The rank
may occupy any formal position; no argument permutation or changed OCaml admission is used.
Body and root-call decoding are constructed for all natural environments and all five bases.
`Certificate.call_stable` proves that additional syntax/call fuel preserves the constructed tree.

The actual `RecursiveRankSecond.qppm` fixture has parameters `(W, d)`, width-dependent local
measurement loops and two retained recursive calls. Native AST/QEC and numerical-report exports
are checked together in `ReportedTargetExamples`: exact raw source/target reading, report source
freshness, all-depth/caller/base call stability and program decoding. The same constructor
accepts the real Lookup report and target export. Five negative controls refuse a missing guard,
a misplaced rank actual, rank shadowing, a nondecreasing call and a forged nondecreasing report.

Validation passes: `reported-target-examples.log` completes 4,097 build jobs, including seven
new constructor proof gates, fifteen example gates and the two generated report/layout gates.
`rank-second-native-regression.log` passes the existing 168 recurrence comparisons and native
second-rank lowering/refusal controls. `rank-second-prepared.log` confirms that the new source
also passes the production preparation command's lost-operation, unprepared-ancilla and
unresolved-producer checks. Its four loop-layout obligations remain explicit in the prepared
QEC; successful preparation is not a quantum certificate. Both exports and the proof are
registered for ordinary review/regeneration, including fresh-artifact hash comparison.

This closes a concrete target-construction restriction identified in the code-derived table.
It does not yet generalize the source-side first-rank admission, establish source-history
completeness from native lowering, handle every external-callee control form, or prove the
remaining M5-M8 claims. The earlier first-rank APIs and their clients remain intact. There is
no new OCaml miscompilation claim in this increment and no new proof axiom.

## Report-backed source readiness and normalized rank expressions (2026-09-16)

`ReportedSourceConstruction` removes the corresponding source-side first-formal restriction.
Each source call argument is independently lowered by `SourceIndex.lower`, normalized and
matched to an actual report edge. `Arguments.values` and `Arguments.called` prove equality
under full caller evaluation and formal binding, then `Edge.decreases` reuses the checked
report's decrement equation. No hidden restriction on other scalar/array values or placement
maps is introduced. Parameter positivity tests use the same normalized-value check; runtime
record guards cannot establish a positive rank. All three loop forms preserve the rank only
when their binder is fresh. The recursive induction constructs source expansion readiness at
the rank-derived budget, and source expansion is stable under every additional fuel amount.
This is termination/readiness evidence, not a source-to-target instrument equality.

The existing `RecursiveRankSecond.qppm` now spells its test as `d+0` and its self arguments as
`W+0, d-(0+1)`. This exercises the actual native folding admission instead of assuming an exact
AST spelling. Production preparation accepts it (`rank-normalized-prepared.log`), and SHA256
comparison with the previous prepared output confirms byte-for-byte identical QEC. The native
AST and report fixtures were regenerated. `ReportedSourceExamples` checks its exact source
through the raw-reader equation and proves arbitrary-depth, argument and placement readiness
and fuel stability. The real Lookup source/report also pass. Five source mutations reject
missing/static-rank guards, runtime-only guards, misplaced rank arguments, rank shadowing and
nondecreasing recursive calls.

Validation: `reported-source-build-final.log` passes all fourteen new core proof gates.
`reported-source-examples.log` completes 4,099 build jobs with thirteen source example gates,
and rechecks the fifteen existing report-backed target gates and generated report/layout
proofs against the normalized fixture. Review imports and direct raw-file reread registration
include the new source client. No OCaml implementation changed in this increment; the previous
full native suite/corpus result remains separate from the new preparation/hash checks. No
full root build or full review-script run is claimed. The old first-rank APIs remain available
for existing clients, while the report-backed path now covers both sides at any rank position.
M5 still needs general source histories and emitted-operation correspondence from lowering;
readiness and target decoding are not substitutes for that semantic composition theorem.

## Descending record consumers and raw sparse quantum files (2026-09-16)

Following the native record-lookup obligation exposed an actual missing compiler context:
`Rules1.lower_in` registered ascending loop binders in `c_binders`, but omitted descending
binders. `DescendingRecordRead.qppm` first calls a measurement producer, then reads `c[j]`
in descending order. The exporter refused it with "trip membership or source-index inversion
is unproved" (`descending-record-before.log`). Registering `(v, 0, hi)` in the descending
body fixes the valid read while retaining the existing range check. The regression checks
direct and called producers at lengths 0 through 32, comparing all emitted selectors in
execution order, and rejects both corresponding out-of-range consumers. Production
preparation now accepts the actual fixture. This is a false-refusal fix, not evidence of an
accepted miscompilation in the prior implementation.

`DescendingRecordRead.lean` independently reads the actual source and generated QEC. It
extracts the real measurement protocol and conditional selector, and proves the descending
bounds, producer-trip membership, exact selected record pair, and pair disjointness for
arbitrary natural indices. It does not claim whole-file quantum coverage for this fixture.

The raw quantum entry point previously only used `DynamicFileQuantum`; compiler receipts
with unused allocation slots instead use `SparseReplay`. `ArtifactFileQuantum` connects the
same independent readers to the already proved common `FileQuantum` checker. Its correctness
theorem reuses `FileFuel.correct`, with no new quantum axioms or compiler model. The old dense
entry point and signatures are retained. `ArtifactGapQuantum` proves whole-file acceptance
and source/target quantum execution for the actual `ParameterGap.qppm` and emitted `.qec`
at every natural parameter and sufficient execution budget. The printed tree has normalized
indices and differs from the exported AST; the proof checks the parsed tree directly.
Two frozen raw mutations (CCZ delivery into a one-slot T band and reuse of the preceding
logical band) still parse but fail the common checker on both parameter branches.

Validation: the complete native suite passes (`descending-record-suite.log`), including 66
new reverse traces and two refusal controls. Corpus regeneration/check passes all 31 sources,
with all 26 positive artifacts identical and five negative controls preserved
(`descending-record-corpus.log`). Fresh ParameterGap QEC also matches the checked artifact
byte for byte. The new export, proof targets, direct raw-file rereads and freshness comparisons
are registered in `ReviewQecExamples.ps1`; no full review-script or full root build is claimed.
`gap-descending-final.log` completes 3,945 Lean build jobs: the three generic raw-file gates,
eight raw gap-example/control gates and nine descending-record gates all pass without new
axioms or unfinished proofs. Review-script syntax and scoped whitespace checks also pass.
The new raw-file endpoint is sound on acceptance, and this parameterized gap example is
accepted uniformly. General accepted native lowering-to-replay completeness remains open.

## Generated source-multiplicity gate (2026-09-16)

Numerical recurrence validity and rank-decrease readiness did not connect `report.children`
to the actual source body. `ReportedMultiplicityExamples` demonstrates the missing obligation:
replace the second-rank binary report by unary formulas while retaining its two self edges.
The old numerical and source-readiness checks accept the altered report; the source has two
immediate self entries at rank one. This is a counterexample to using those checks as evidence
of a sufficient branching bound, not a newly discovered bug in native `child_count`.

`ReportedSourceMultiplicity` is a small adapter over the existing `SelfCallMultiplicity`
generator and soundness theorem. It checks the report, looks up the actual source gadget,
matches the formal parameters, constructs its existing source bound, and compares that bound
with the reported children. Its conclusion quantifies over every scalar/array/placement
context. It counts immediate self entries; recursive descendants and individual emitted
resource placements remain separate obligations. External calls do not prevent this local
counting check, matching the native counter's scope. No duplicate counter/proof is retained.

`export_recursion` now includes the source AST and generates `source_multiplicity_accepted`
alongside the existing numerical and final-cursor gates. The four registered report artifacts
were regenerated from RecursiveLoop, RecursiveRankSecond, RecursiveTrailingCost and real
Lookup. The second-rank report's source is also related to independently read source bytes.
Controls cover the undercount, all three loop forms, nested multiplicity, empty loops and
symbolic loops with/without recursive calls. Existing arbitrary-parameter rank/decoder clients
continue to use their unchanged interfaces. Source/target parametric histories, placement
and full production correctness are not inferred from this gate.

Reviewing native `child_count` also exposed a mismatch in the old proof checker: OCaml folds
the trip difference, while Lean demanded two constant endpoints. The shared proof producer
now uses a certificate for `hi - lo`. Its existing bound constructors and theorem signatures
remain available. Two `ArtifactSurface.foldIndex` cases, covered by its unchanged universal
soundness theorem, handle `(x+m)-(x+n)` and `(x+m)-x`. Thus `for d <= j < d+2` and
`for d+2 <= j < d+4` receive bound two, while reversed endpoints yield zero. Native tests parse
and compile these cases and check the actual reports; Lean proves the count for every context.
This closes the demonstrated admission mismatch without duplicating the source counter.

Validation: the full native suite passes (`multiplicity-native-suite.log`), including the
three symbolic-endpoint cases and 4,320 recursive replay traces. Corpus regeneration/check
passes all 31 sources, preserves all 26 positive artifacts byte for byte and retains the five
negative controls (`multiplicity-corpus.log`). The shared folding and multiplicity soundness
proofs pass in `multiplicity-span-core.log`. Review-script syntax and the new handwritten
proof files' width/unfinished-proof scans also pass. These checks do not establish general
accepted-lowering completeness.

The replay matrix was then extended with shifted ascending/head-first and reversed-empty
recursive loops, checking actual emitted allocations, preparation ports, measurement order
and outcome reads rather than only report counts. All 7,560 traces pass, as does the actual
Lookup source at depths 0–3 with three outcome streams (`multiplicity-span-replay.log`).

Final Lean integration passes in `multiplicity-final-lean.log` (4,317 jobs): the two adapter
gates, 21 source-multiplicity regression gates and four generated report gates are checked,
alongside the selected raw-file, quantum, resource and parser clients. The shared arithmetic
soundness theorem and all-context shifted-span bound pass. No unfinished proof, native
evaluation axiom or new axiom is introduced. This is the named targeted integration build,
not a full root build or complete run of the example-review script.
