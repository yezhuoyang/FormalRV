# Compiler-first correctness work

## Active scope: resource verification (2026-09-17)

The user's newer direction supersedes the implementation queue below. Follow the four
deliverables and stopping criteria in
[the resource-first completion plan](../FormalRV/Compile/COMPLETION_PLAN.md).
Assume QPPM algorithmic correctness. Reuse local surgery/extraction/magic proofs, check that
lowering omits no required work, and connect all actual protocol resources and parameter
calculations to the existing same-artifact resource certificates. FT overhead remains an
explicit obligation; ideal extraction correctness alone does not establish it.

Do not continue the global recursive quantum-replay construction merely to close the old M5.
The old M5–M8 semantic/refinement requirements are deferred, not completed. Native plan data
should support structural/resource validation; full quantum histories are no longer a required
intermediate result. The sections below preserve earlier implementation evidence and context.

The first resource audit fixed a descriptor-free batch that lowered to routing without any
measurements and produced a Lean-checked Steane extraction fault witness. The latter prevents
equating bare-check counts with sufficient FT overhead. See
[the resource protocol audit](RESOURCE_PROTOCOL_AUDIT.md) for exact scope and validation.

The user redirected this work on 2026-09-16: prioritize actual OCaml defects and refactor the
implementation to reduce proof work. Pause expansion of the parallel Lean compiler. Existing
semantic theorems remain available; M5 is not relabeled complete.

## What paid off, and what did not

`Rules1.recursive_stub` extracts the actual finite self-call interface from the mutable
lowering pass. Both probing and final lowering now call this function with four explicit
widths. The opaque `Recursive_contract.t` remains opaque; read-only name/formal accessors
prevent pairing an admitted rank with a different gadget. Sixteen parsed effect/rank cases
exercise the real call arm and emitted QEC, with 320 independent cursor checks. This change
preserves behavior; it does not claim a new compiler bug or prove native implementation
refinement. `RecursiveStubReturn.certified` joins the existing record and preparation return
proofs on the same predecessor cursor, directly from executable replay and a checked effect
table. The actual CCZ/guarded-overwrite artifact passes this joint boundary at depths 0–2.
The finite open-body construction and decreasing-rank replay proof still require work.

Following the native preparation stub produced the companion finite port-history theorem,
including an adapter for executable sparse-checker receipts. The actual recursive CCZ/guarded
overwrite fixture then exposed a concrete raw-reader omission: emitted empty branches contain
`skip`, which the Lean reader rejected. The fix adds the program node to the existing reader;
the checked fixture also rejects a malformed `skip garbage` line. Native acceptance/refusal,
QEC round trips and source/target trace tests cover the same return cases. No new native
miscompilation is claimed from the reader defect.

The recursive-return review exposed a representation mismatch rather than a new native bug:
OCaml's recursive stub returns namespace barriers, while the common Lean summary formerly
required structured exact exports. A barrier constructor now lives in that existing summary,
and `RecursiveReturnHistory.inferred` obtains its ordered finite history from sparse replay
and the existing source effect inference. Existing public proof statements stay unchanged.
This avoids demanding information that the native stub does not emit; it does not solve the
remaining recursive open-body/replay construction. Ten parsed native boundary controls and
30 mixed C/M replay traces check definite, guarded and different-slot rewrites.

The next implementation review found two native code-admission gaps by comparing `Code.check_wf`
with the existing Lean logical-basis and signed-dependency checks. The real preparation command
accepted `AnticommutingLogicalX.qppm`: its X–Z table is correct but its two logical X rows
anticommute. It also accepted `InconsistentSignedCode.qppm`: `XX`, `YY`, `ZZ` multiply to `-I`,
so their simultaneous positive eigenspace is zero despite valid binary rank. Exact pre-fix
QEC outputs are archived under `FormalRV/Examples/CompilerExport`.

The production gate now checks X–X and Z–Z commutation and computes binary rank with signed
Pauli elimination, using `i^phase X^x Z^z` and retaining the multiplication phase. It shares
the existing rank API rather than adding another independent validator. Same-letter uniform
logical rows take a sound fast path. Native regressions exercise both public compiler entries,
valid signed/redundant rows, an opposite-sign duplicate, and 3,000 commuting signed groups
against independent site-by-site product enumeration, both compactly and across a machine-word
boundary. `CodeBasisGate.lean` associates the archived native declarations with the existing
Lean checks. All 12 gates pass in `code-basis-lean.log` (3,728 build jobs), including independent
source/target reads, acceptance by the insufficient cross-axis check, same-axis anticommutation,
signed inconsistency and impossibility of the required code certificates.
This is a compiler fix motivated by existing proofs; no universal proof of the new OCaml
elimination algorithm is claimed.

Native validation passes: `code-basis-suite.log` records the full suite including 7,560
recursive source/target traces and the signed-group regression; `code-basis-corpus.log`
records 31 compiled sources, 26 unchanged positive QEC artifacts and five preserved negative
controls. `code-basis-before.log` records both original production acceptances;
`code-basis-refused.log` records both corrected refusals with no output file written.
The focused final regression additionally passes 256 consistent/inconsistent dependency cases
on three or four independent mixed-Pauli generators (`code-basis-gate-final.log`). These use
independent finite-group enumeration, rather than another implementation of bitset elimination.

The recursive-loop multiplicity review found overlapping child allocations and changed OCaml.
The subsequent target-decoder construction established termination/decoding for actual Lookup,
but found no further OCaml defect and did not establish source equivalence. Its proof count is
not a measure of progress toward the compiler's correctness.

The direct OCaml review then found a second allocation defect: `recursion_formal` guessed a rank
from one call; the resource solver assumed stationary per-level costs without checking recursive
arguments. In `RecursiveChangingCost.qppm`, children call walk(d-1,W+1). At d=2,W=1, old emitted
children start 18 physical qubits apart, but the first child's own header requires 24. The six
qubit overlap is reproduced from archived native QEC by `test/recursive_contract.ml`.

## Implemented boundary

`lib/recursive_contract.ml` isolates pure recursive admission and resource solving from the
mutable `Rules1.lower_pass`. Every self edge must decrease the selected rank under an explicit
positive parameter branch. Runtime guards do not establish that fact. Loop shadowing and arity
are checked. The stationary unary/binary solver checks that every parameter appearing in any
local resource cost is unchanged at every self call. Arguments unrelated to cost may change.

The previously unsafe changing-cost program is now refused with a specific diagnostic. Supporting
such programs requires a nonstationary resource summary; reusing the stationary formula is wrong.
The native test also checks every resource class, wrong recursive edges, missing positivity,
rank shadowing and cost-independent argument changes. No new Lean theorem was added for this fix.

Validation: the full OCaml test suite passes (`compiler/_scratch/recursive-contract-tests-final.log`).
The corpus compiles 31 files, leaves all 26 positive artifacts byte-identical and preserves the
five negative controls (`recursive-contract-corpus-final.log`). No examples were overwritten.

## Current code-derived target

[Recursion correctness target](RECURSION_CORRECTNESS_TARGET.md) maps the actual analyzer,
solver and lowering caller to their obligations. It records two concrete differences from earlier
proof assumptions: the rank need not be first, and inactive branch reservations make header
size different from active consumption. The solver API now carries its own parameter binding
information; it cannot be paired with an unrelated gadget. This smaller boundary is the current
target before another broad compiler-plan refactor.

The numerical OCaml reports now have a Lean checker and universal environment/call-binding
theorems, exercised on actual RecursiveLoop and Lookup output. Reviewing the adjacent emitted
layout found another concrete bug: at zero rank, skipped self calls reserved positive leaf widths,
so operations after the branch could overlap the parent. The compiler now guards all four
self-call reservations by positive caller rank. An archived-output regression demonstrates the
old collision and checks the corrected emitted frames; the guard's recurrence equation is proved
in Lean. See the target document for the remaining source/probe/emitter connection. This is
progress on compiler soundness, not completion of M5 or whole-file quantum correctness.

The next completed connection checks the actual final cursors from `Rules1.lower_pass` against
those solved frames, uniformly in all parameters. Lookup and both recursive regression programs
pass; the previous unguarded reservation rule is rejected. Failed probes cannot fall back to
zero-width recursion, and the two identical ascending-loop allocators now share one code path.
The next proof must concern individual emitted operations and source replay inside these frames,
not another numerical envelope or a client-supplied layout derivation.

## Next implementation steps, in order

The actual walk now exposes optional immutable `Rules1.lowering_plan` evidence. This is the
beginning of step 2's explicit-state boundary, not a replacement semantic compiler. Each node
retains its source, emitted syntax, before/after record and port bindings, four counters,
lexical binders, name supplies, actual loop pitch and selected call summary. A recursive call
contains the finite native stub and no child plan. Completed gadget plans come only from the
final solved pass; probes and diagnostic retries do not publish plans. Capturing is opt-in,
and tests compare the complete captured/uncaptured compiler results for equality.

`export_plan` serializes this previously invisible metadata directly into `NativeLoweringPlan`
data and saves the associated QEC bytes. Its root check checks one-to-one body association,
not semantic correctness of the state transitions. This makes the native open body concrete
before attempting decreasing-rank closure; it avoids asking `CommonCallBackend.ranked` to
manufacture a complete self-call receipt during construction. The remaining verifier must
validate these actual transitions and compose them using local laws and decreasing recursive
calls. No such semantic certificate is inferred merely because a plan was exported.

Native tests cover the actual RecursiveLoop, RecursivePortPreservation and RecursivePortRewrite
fixtures, a forward-reference retry, billion-depth witness independence, guarded CCZ bindings,
descending/parameter control and failed-subtree isolation. The full suite and unchanged positive
corpus pass (`lowering-plan-suite.log`, `lowering-plan-corpus.log`). Real Lookup also exports
three finite body plans. The recursive CCZ plan/QEC regenerate byte for byte and its QEC is
identical to the existing independently replay-checked artifact (`lowering-plan-fresh.log`).

The targeted Lean integration passes (`lowering-plan-lean-final.log`, 4,063 jobs). It checks
the actual source/target bytes, finite self summary, rank-parametric resource widths and guarded
port snapshots. Semantic transition validation and recursive replay construction remain open;
these concrete assertions do not replace either obligation. New plan exports reflect text as
Unicode characters to keep kernel comparison practical, with native Unicode/refusal controls
and byte-identical ordinary exports.
The final full native suite passes after the reflection change (`lowering-plan-suite-final.log`).
All five repaired direct Lean review commands also pass (`review-multifile-fixed.log`).

The loop/call resource part of step 2 is now extracted into `lib/resource_frame.ml`: one pure
four-coordinate loop placement and one call reservation function, used by the actual compiler.
`test/recursive_replay.ml` checks source/target operation histories and active frame allocations
for 1,440 generated executions and actual Lookup runs. Mutations demonstrate detection of
intermediate overlap, wrong magic destinations and wrong selectors even with unchanged final
counters. No new compiler defect or universal proof is claimed by this regression/refactor.
The local protocol plan extraction is now implemented as described below. Automatic source/target
proof construction remains outstanding.

The next review found a concrete missing observation in the existing Lean replay contract:
parent syndrome ancillas. The actual FourTwo SharedParent export supplies a kernel-checked
counterexample to allocation preservation under the old comparison. The strengthened comparison
now preserves every allocation list and the whole-file resource-check result through checked
emitted syntax (`ReplayAllocationTransport.emitted_file_check`). This repairs the existing
transport boundary; it does not construct the initial placement or source histories. Those two
M5 obligations below remain open. Native replay, four corruption controls, fixture regeneration,
the corpus and the affected Lean proof clients pass; production OCaml is unchanged this checkpoint.

1. **Implemented:** `lib/local_plan.ml` owns pure measurement and preparation plans. A measurement
   plan receives the code, resolved operands and source destination; it supplies the eight QEC
   instructions, all affected cursor endpoints and the returned parity selector. A preparation
   plan supplies allocation, explicit T/CCZ/Y+ delivery, logical cursor and ordered source-port
   bindings. Abstract types prevent callers from editing one projection independently. Rules1
   retains source admission/lookup and installs the generated bindings. The obsolete mutable
   allocation helpers and duplicated leaf assembly are removed. This is an implementation
   refactor, not a new proof that accepted OCaml lowering supplies every semantic invariant.
2. Make sequence/branch/loop composition consume and return explicit state: resource cursors,
   reserved ports, active ports and record bindings. Separate analysis from emission; remove
   exception-driven probing and global diagnostic state incrementally. Finish when the plan
   carries the loop/call summaries currently rediscovered by the Lean compiler.
3. Use the existing quantum theorems to verify the small plan interpreter and its QEC emitter.
   Check the OCaml-produced plan against the actual source, declared code and emitted syntax.
   A plan emitted by OCaml is evidence to check, not a trusted proof of itself. Keep parser/text
   linkage explicit. This changes the proof architecture; it does not bypass source correspondence.

Do not add another adapter theorem merely to keep the existing proof hierarchy growing. A new
proof should discharge a named final correctness obligation or protect a concrete compiler rule
or defect. Start each step with an actual example or counterexample and define its completion
condition before implementing it. Preserve gadget calls, symbolic parameters, virtual qubits and
loop structure throughout. General stabilizer/QLDPC code support remains the intended boundary.

Local-plan validation is complete: the full native suite, 4,320 replay cases and five corruption
controls pass. The corpus has zero changed positive QEC artifacts. Fresh SharedParent,
PortOverwrite and RecursiveLoop exports match the existing Lean fixtures, whose relevant
resource, source-match and preparation proof clients pass. Exact logs and the remaining two
M5 obligations are recorded in the code-derived target; no new universal theorem was added.

A subsequent code review fixed an unnecessary recursive-call refusal: the stub now invalidates
prepared-port bindings only when source effect inference permits preparation. The new
`RecursivePortPreservation` fixture was refused before the change; an otherwise identical callee
that does prepare a port still blocks stale imports. `EffectPortReturn.inferred_lookup` proves
the return-lookup rule using the existing effect soundness theorem, and the actual fixture
instantiates it from a generated initial preparation. The general call-composition derivation
remains a premise; this does not close M5 or add another compiler model.

The next allocation review found two actual accepted integer-wrap cases in the extracted local
plan. Parent syndrome width, symbolic parent reservation and paired outcome/check width now
use checked multiplication. Native negative controls reproduce both former acceptances; Lean
proves the multiplication guard's exact natural bound and no-wrap property. The complete
recursive preservation fixture now has automatically constructed receipts and allocation/return
checks for depths 0–3. This removes supplied histories for those instances, not for arbitrary
accepted recursive lowering. The two universal M5 constructions remain the finish line.

The call-return review then found a wrong-measurement miscompilation at ordinary parameter
sizes. A callee export's bound trip captured a caller argument or record offset. A small pure
`protect_export_binder` helper now renames the bound metadata before insertion. The existing Lean
substitution theorem's freshness premise identified the implementation obligation; a new general
renaming/endpoint proof justifies the correction. The actual before/after exports are checked
in Lean, and 1,440 generated placements cover argument, base and wrapper capture. Both old and
new artifacts pass allocation checks, while only the corrected artifact matches the source.
This is concrete compiler progress; it does not replace the two universal M5 constructions.

The allocation-construction input is now removed from a production-facing quantum endpoint.
`ReservationProducer` reads the emitted operations and computes monotone windows in all four
namespaces, retaining guarded reservations. Its soundness uses the existing allocation model;
its completeness theorem accepts every derivation in that model. The guarded-loop quantum
example now uses this generated certificate instead of a supplied allocation proof. Uniform
acceptance of every admissible OCaml lowering remains unproved.

Reviewing declaration admission during this integration found another real miscompilation:
duplicate gadget names let the dependency-order lowerer choose a different definition from the
source interpreter. The parser and AST entry points now refuse the duplicate by name. The old
X-versus-Z output is frozen and rejected by Lean, and unique forward declarations still compile.
The full native suite, quantum example and corpus checks pass; see the code-derived target for
the exact remaining boundary and validation logs.
