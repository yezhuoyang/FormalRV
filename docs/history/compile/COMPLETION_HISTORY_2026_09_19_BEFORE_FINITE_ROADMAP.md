# Resource-first compiler completion plan — audited 2026-09-19

**M5 remains open. The 96% estimate is withdrawn.** It had no defensible work denominator.
Do not describe the remaining obligations as the last 4% or as merely mechanical.
[The estimate audit](PROGRESS_AUDIT_2026_09_19.md) records the evidence and limitations.

## Scope and finish line

Assume QPPM algorithm correctness. Independently certify the actual source, selected code,
QEC output and, only where its claims require it, system output and service profile:

1. Required source operations, control multiplicity, operands and resource parameters survive.
2. Surgery, preparation, magic delivery and signed-code syndrome extraction use the required
   local implementation and explicit initialization, outputs and resources.
3. Those resources fit the same artifact's reported bounds, including encoded blocks,
   ordinary helpers/check ancillas, records and explicitly selected private service workspace.
4. Physical work, peak and runtime claims additionally use the checked system trace and its
   stated machine/service assumptions. QEC address capacity is not physical service work.

The final endpoint must not require a supplied whole-program replay, quantum intermediate
states or the desired resource inequality. Programs retain parametric loops and gadget calls.
Instance certification and uniform certification of a parameter family are different claims.
Unsupported inputs must fail closed; universal acceptance of every valid source is not required.

Noise suppression, decoder performance, magic-state fidelity, geometry, and new fault-tolerant
circuits are outside scope. Their explicit implementation assumptions do not waive accounting
for declared resources. Physical implementation of an opaque rotation is not a new obligation
for a claim limited to QEC magic demand and workspace.

## Checkable progress

| Measure | Latest recorded result |
| --- | --- |
| Required positive QEC output freshness | **36/36 — 100%** |
| Historical/refusal controls | **15/15 preserved** (nine archived controls, six required refusals) |
| Native regression suite | **Passed** on retained changes |
| Generic ordinary range and actual parametric loop certificate | **Passed Lean clean gates** |
| Native call admission to decoding/entry/return | **Passed**; used by the helper fragment and recursive self-call resolution |
| Automatic sequence and primitive certificate construction | **Passed**; replaces manual relocated loop-body assembly in the existing parametric whole-file theorem |
| Native runtime guards and erased wrappers | **Passed**; all three guard lowering paths, embeddings and constant-selected branches; exact guarded-file bounds for every environment |
| Complete current system release | **Not passed**; 27 ordinary system inputs are required |
| Final resource-verification endpoint | **Open**; four exits below remain partially complete |

These counts are not an overall completion percentage or a remaining-time estimate. The
latest corpus run is `compiler/_scratch/m5-generic-loop-corpus.log`; the range proof build is
`compiler/_scratch/m5-generic-loop-example.log`. Detailed native and performance evidence is
in [the range checkpoint](NATIVE_RANGE_CONSTRUCTION_CHECKPOINT.md). No full release pass is
inferred from a saved-file reader check, a witness example, or an interrupted profiling run.

`NativeResourceConstruction.generate` now walks exported sequence trees and constructs a
uniform certificate for all environments, enclosing frames and relocation offsets. It uses
existing coverage, preparation, measurement and allocation gates, derives sequence seams,
and closes the continuation itself. Supported cases are sequences, no-op, T/Y+/CCZ preparation,
measurement, symbolic rotation, frames, conditional frames and nested runtime guards (including
the direct guarded-measurement path), embeddings and constant-selected parameter branches.
Other nodes fail closed. Runtime guards retain their actual
decoded record selectors and reserve their entire body on both outcomes. The constructor checks
the native entry/exit seams and derives child certificates recursively. `ResourceComposition.Relocated.body`
now obtains its certificate from this constructor without a supplied instruction list or
intermediate cursor equalities. Its existing loop/file/artifact theorems retain their statements.
The normal integration build passed all clean gates (3,991 jobs):
`compiler/_scratch/m5-native-sequence-integration.log`. Fresh OCaml export of
`compiler/test/fixtures/translation/ReservationLoop.qppm` matches both registered Loop artifacts;
export log: `compiler/_scratch/m5-native-sequence-export.log`. No OCaml production change or
new compiler bug is claimed for this step. This is not yet a generator for arbitrary controls
and calls, nor a completeness theorem for every plan accepted by the native passes.

The guard extension passed the normal `Audit`/`Relocated` integration build (4,055 jobs), including
all existing negative controls: `compiler/_scratch/m5-native-guards-final.log`.
`Audit.guarded_all_parameters` now derives decoding of the exact saved `Guarded.target.body`
and bounded, pairwise-disjoint allocations in all four spaces for **every** environment:
physical 12, outcome records 8, syndrome records 0, logical blocks 6. No intermediate schedule,
cursor seams, runtime outcome or desired inequality is supplied. Existing syntax-comparison
proofs connect the generated relocated certificate to the original syntax.

Fresh OCaml regeneration matches both Guarded artifacts (`m5-native-guards-export.log`);
the native guard regressions pass (`m5-native-guard-regression.log`). Fresh exports of
`checked_nested_guard.qppm` and `checked_empty_guard.qppm` also pass their artifact gates
and automatic segment construction (`m5-guard-nested-lean.log`, `m5-guard-empty-lean.log`, all
under `compiler/_scratch/`). The empty-guard example exposed missing constructor support for
an erased constant branch; that verifier coverage gap is fixed. No OCaml production bug or
production change is claimed. `TargetAtoms` removes the unnecessary `CursorReachability`
physical-layout dependency from allocation comparison; the existing reachability theorem is
unchanged. The superseded heavy integration run was stopped, not counted as a passing test.

## Four fixed exits

| Exit | Reusable completed evidence | Exact remaining closure |
| --- | --- | --- |
| **R1: Local protocols and manifests** | Surgery/code proofs; signed/non-CSS extraction; explicit preparation checks; decoder and magic source-resource bridges | Finish the production-path inventory and bind every primitive/profile used by the release corpus to its local contract and all claimed resource fields. Name any missing path before adding a proof. |
| **R2: Source coverage and parameters** | Actual native coverage/operand/record passes; scope, code selection, headers, pitches, table maxima and recursive admission; checked formal renaming | Complete the source-loop normalization association and the structural soundness connections needed by the final resource claim. Keep all source constructors and legitimate erasures accounted for. |
| **R3: Whole-program resource composition** | Automatic per-environment allocation certificates; checked local/relocated primitives; generic ordinary-range construction; selected all-parameter examples; actual system service examples | Derive the recursive child/context premises from accepted native plans across nested relocated controls and recursive calls. Join required source/service counts to that same-artifact resource endpoint. |
| **R4: Artifact and release** | Independent source/QEC association; original Lookup data certificate; public instance-resource driver; fixed manifest and wrong-output controls | Connect R1–R3 in the public endpoint and complete the current manifest's fresh system/fixture validation, including resource/schedule checks for the claims actually made. |

None of these four entire exits is recorded closed. Their remaining sizes are unequal and
uncertain; averaging partial statuses would manufacture precision. M5 closes when all four
exits pass. Deferred semantic research must not reopen the completed resource scope.

## Critical path and speed rules

1. **Prioritize R3's existing missing composition.** Start from `NativePlanCalls` and
   `NativeResourceLoops`, not a parallel compiler or new execution semantics. Native call
   entry/return construction is now [checked and integrated](NATIVE_CALL_CONSTRUCTION_CHECKPOINT.md).
   Sequence assembly, relocated primitives, runtime guards and erased wrappers are now
   constructed automatically by `NativeResourceConstruction`. Next derive nested loop and
   nonconstant parameter-branch certificates from their native checks. Retained calls need a
   call-budget-indexed layer: the current `Segment` quantifies over every fuel value, including
   zero, and therefore describes call-free fragments. Reuse `NativeResourceCalls` and derive
   the required budget/rank conditions instead of assuming a callee receipt. Active recursive
   reachability and enclosing context invariants must come from admission. Another standalone
   local lemma or handwritten example certificate is not that exit.
2. **Inventory R1/service gaps before proving more.** Inspect actual lowering branches and
   emitted fields. Reuse decoder, factory, surgery and extraction results. Do not add generic
   service obligations that no claimed output field needs.
3. **Finish the required R2 normalization link and join the endpoint.** Retain existing public
   theorem contracts; distinguish source validity assumptions from compiler proof obligations.
4. **Run focused checks after each relevant change, then the complete release once ready.**
   Use `scripts/ReviewQecExamples.ps1` with the environment's native build directory. Rebuild
   actual-file checks when artifacts change. Do not repeatedly rerun the entire slow corpus
   while an identified blocking input is unchanged.

Every change must remove a named endpoint premise, repair a reproducible resource bug, or
unblock that fixed release. Do not spend turns on extra example proofs or broad cleanup.
Performance work is justified only when blocking required validation: first isolate a small
replay, then measure the complete blocked phase. A faster substage is not an end-to-end gain.
Report the obligation actually closed, the bug fixed, and the next remaining obligation.
Do not increase progress because of theorem counts, file counts or passing witness samples.

## Fixed corpus and evidence

`FormalRV/Examples/CORPUS_MANIFEST.tsv` is authoritative: **51 sources**, comprising 36 required
positives (27 system, six QEC-only, three fixture-stage) and 15 historical/refusal controls.
Keep the established representatives: Surface, Steane, LP2, signed/non-CSS codes; T/Y+/CCZ;
shared parents; all loop directions and zero trips; guards and branches; recursive Lookup;
nonmonotone synthesis tables; source capture, overflow and deliberate corruptions. Do not
shrink or silently replace this matrix. Regeneration/freshness alone is not resource proof.

Useful checkpoints: [local extraction](EMITTED_EXTRACTION_CHECKPOINT.md),
[decoder connection](EXTRACTION_DECODER_CHECKPOINT.md),
[magic connection](MAGIC_RESOURCE_CONNECTION_CHECKPOINT.md),
[formal scope](FORMAL_SCOPE_CHECKPOINT.md),
[instance allocation](WHOLE_PROGRAM_ALLOCATION_CHECKPOINT.md),
[generic range](NATIVE_RANGE_CONSTRUCTION_CHECKPOINT.md), and
[release evidence](CORPUS_RELEASE_CHECKPOINT.md).

The full pre-audit plan is preserved byte-for-byte in
[the September 19 archive](COMPLETION_HISTORY_2026_09_19_BEFORE_AUDIT.md).
The earlier semantic milestone plan remains in
[the September 17 archive](COMPLETION_HISTORY_2026_09_17.md).
Historical percentages and superseded failures in those archives are not current status.
