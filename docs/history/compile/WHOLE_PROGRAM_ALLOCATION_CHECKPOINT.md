# Constructed whole-program allocation certificates — 2026-09-18

This advances R3/R4. It does not claim that every parameter instance accepted by the native
plan checker has been proved to pass whole-program allocation admission.

## Closed in this checkpoint

`NativeResourceAudit.certify source target environment syntaxBudget callFuel` now constructs
a complete allocation certificate from the actual target program. It uses the existing
`GuardedTargetExecution.expand`, `ReservationProducer.certify` and
`ReservationTraversal.Derivation.windows`; there is no second allocator, resource semantics,
source quantum replay or caller-supplied allocation history.

Successful admission provides:

- exact independent expansion of the target body, including called gadgets and finite loops;
- a constructed reservation derivation through sequence and retained guards;
- bounds and pairwise disjointness for physical ancillas, logical ancillas, syndrome bits and
  outcome bits, against the declared program capacities;
- explicit rejection of unsupported syntax, budget exhaustion, missing scalar parameters,
  reversed/overlapping/nonmonotone windows and insufficient program headers.

Both outcomes of a runtime guard are covered by retaining its body's static reservations.
These are address-space bounds. They are not equalities for peak live qubits, factory/service
work, physical time or noisy fault tolerance. Existing allocations in an external caller's
environment are not included in this whole-file, initially empty allocation derivation.

`ArtifactCertificate` combines this allocation certificate with the existing
`NativePlanArtifact.DataCertificate` on the **same** source, target and plan objects. The
existing certificate still supplies raw-file association, selected code, source-linked local
checks, extraction admission, recursion admission and capacity consistency. An allocation
certificate alone does not establish source coverage or source operand validity.

## Actual Examples and validation

Four freshly exported fixtures in `Examples/ResourceComposition` cover:

| Fixture | Relevant behavior |
| --- | --- |
| Loop | Zero/nonzero trips, T/CCZ preparation and varying rotation workspace |
| Nested | Nested loops and T/Y/CCZ allocations with Steane extraction |
| Recursive | A recursive gadget calling an ordinary helper, including rank zero |
| Guarded | Nested runtime guards, guarded preparations and later unconditional work |

All four source/QEC artifacts passed their 36 clean checks (144 in total). The resource audit
passed 15 clean checks; the generic producer/theorems passed six. The loop at `n=3, e=3` has
derived endpoints `(physical, outcome, syndrome, logical) = (136, 39, 96, 10)`.

Negative controls reject physical capacity 135, classical capacity 95, a duplicated body,
omitted parameters and exhausted syntax/call budgets. All four proof/QEC pairs match fresh
native regeneration exactly after normalizing only the output-file path in the proof.

The wider matrix regenerated 18 native sources and passed allocation admission at parameter
points 0, 1 and 3 (54 runs). `e` is 3 at each point; other declared scalar parameters take the
point value; these fixtures use the empty array environment. All 54 instances were also
kernel-checked in 18 clean theorems over the freshly exported ASTs. The independent raw-file
reader probe passed the same 54 runs. This is finite regression evidence, not a universal
parameter-family theorem. The wider matrix did not rerun all old native-plan proof obligations;
the four new saved fixtures did.

`ReviewQecExamples.ps1` now regenerates/checks the four saved fixtures and adds the 54-instance
allocation obligation to its 18-source coverage batch. Its new sections were exercised
separately; the complete repository release script has not been rerun in this checkpoint.

Logs are under `compiler/_scratch`: `resource-audit-build.log`,
`resource-composition-audit.log`, `resource-guarded.log`, `resource-matrix/probe.log`,
`resource-matrix/kernel.log` and `resource-gate-cli-final.log`.

## Uniform emitted-file follow-up — 2026-09-18

`ResourceComposition.Emitted.accepted` proves that the public whole-file resource checker
accepts the actual saved `ReservationLoop` output for **every** natural `n` and `e`, with
arbitrary table environments. Syntax budget 7 suffices independently of the number of loop
iterations; call fuel is arbitrary because this file contains no calls. The proof includes
the initial surgery and T delivery, the relocated CCZ/surgery/rotation loop, and zero trips.
`Emitted.certificate` combines this result with the existing source/code/text/freshness
certificate on the same file objects.

The derivation connects the independent decoder to the actual emitted syntax and proves
containment and disjointness in physical-ancilla, outcome, syndrome and logical-ancilla
address spaces. The final capacities are read from the actual file declarations. They are
not assumed windows or finite samples. These remain QEC address-space bounds, not a theorem
about total physical service work, execution time or noisy fault tolerance.

The reusable `NativePlanWindows` lemmas derive leaf windows from accepted measurement,
preparation and rotation checks in arbitrary environments and gadget frames.
`NativePlanLoopWindows` composes the existing symbolic pitch check with the existing
allocation scheduler. `ResourceComposition.Uniform` applies these to the native plan's local
body. The complete emitted-file proof is specialized to this Example's final layout;
it does **not** discharge the generic native-plan induction for calls, recursion or nested
table-dependent loops. `NativeResourceAudit.complete` connects a composed derivation and
validated declarations to success of the actual whole-file checker.

All four saved resource-composition artifacts were regenerated from the current OCaml
compiler and matched exactly, allowing only the proof's output-path substitution. No new
OCaml bug was found. The new modules are included in the root import and review gate.
Focused logs: `native-windows.log`, `native-loop-windows.log`, `native-uniform-example.log`,
`resource-completeness.log` and `emitted-uniform.log` under `compiler/_scratch`.
The normal targeted Lake build of `ResourceComposition.Emitted` and `ResourceComposition.Audit`
completed successfully (4,089 jobs, predominantly cached dependencies); see
`compiler/_scratch/uniform-allocation-build.log`. All new declarations passed clean-axiom
checks, and the existing positive and negative allocation regressions passed again. The
updated review script also passes PowerShell syntax validation. This targeted build is not
the complete repository release gate.

This closes uniform whole-file allocation admission for this source family. General
accepted-plan composition, service/counter connections and the complete release gate remain
open. The engineering estimate is **95% ±15 percentage points**; this is not a claim that
95% of arbitrary compiler programs have a uniform certificate.

## Uniform recursion and synthesis tables — 2026-09-18

Two additional whole-file families now reach the same public allocation certificate:

- `ResourceComposition.RecursiveFile.certificate` checks the actual saved recursive
  helper-calling output for every natural depth, arbitrary table inputs and arbitrary
  incoming frames in the body induction. The root uses `3*(depth+1)` physical ancillas
  and `2*(depth+1)` outcome records. Rank zero, the disabled recursive arm, ordinary
  helper calls, recursive argument binding and frame advancement are included. The
  syntax budget is `4*depth+7` and the call budget is `depth+2`; neither is assumed
  sufficient. At depth two, reducing the physical capacity to eight or the outcome
  capacity to five is rejected by the actual checker.
- `ResourceComposition.TableFile.certificate` checks the newly saved `Table.qppm`
  and its actual native output for every natural loop length and **every** synthesis
  table environment. It uses the `tablemax` pattern used by Shor synthesis requests,
  without assuming monotone table entries. It also proves that the decoded T-state
  requests sum to the original `tSynth` entries. A nonmonotone three-entry control
  requests 23 T states and rejects using the last workspace entry as the pitch.

The recursive and table proofs pass 19 and 13 clean-axiom checks respectively; the new
table artifact passes its 36 checks. Their normal targeted Lake build succeeds
(`uniform-family-final-build.log`). Both proof/QEC pairs match fresh native regeneration
after substituting only the generated proof's QEC path. They are included in the root
imports and the review script; the script passes PowerShell syntax validation.
Focused logs are `recursive-file.log`, `table-file.log`,
`recursive-uniform-regeneration.log` and `table-uniform-regeneration.log` under
`compiler/_scratch`.

These are uniform theorems about two complete source families, not the generic theorem
for every accepted native plan and not a full Shor resource certificate. The three
general finish-line obligations below remain open; the estimate stays at 95%.

The subsequent full R1 corpus scan also exposed a review-driver defect: a deliberate
typed refusal of `ControlScope/UnboundBad.qppm` was counted as a positive failure.
`qec_corpus` now preserves and reports refused `Bad` controls, while the same invalid
input under a positive name fails. Its executable regression checks both check/write
modes, accepted specification controls and artifact IO failures. Generic failures,
concurrent edits and filesystem errors are never waived by a control filename.
The complete native test suite passes (`scope-close-native-suite.log`, exit 0).
The final executable control regression, including its additional IO-failure case,
also passes (`qec-corpus-controls.log`, exit 0).

The read-only full scan (`scope-close-qec-corpus.log`, exit 1) visited 50 sources:
40 compiled, one deliberate `Bad` refusal, and nine other refusals. Of the 35 compiled
positive sources, 21 differ from their saved QEC. Several refusals/differences are frozen
`Before` bug reproductions; the two original Lookup sources are still refused for
global-capacity capture. No corpus output was overwritten. These results expose a
release-matrix classification/freshness obligation, not successful release closure.
New QEC-only examples have no authored machine contracts; no system claims or invented
`.sysprog` inputs were added just to satisfy the older all-source system-roundtrip loop.

The full compact Lookup attempt now reaches actual false checker results, in addition
to a target-text simplification limit: prepared-port bounds and emitted extraction
admission reject the candidate. See the compact-artifact checkpoint for the ongoing
diagnosis. Increasing memory alone cannot close those checks.

## Public command

From the repository root, with the native OCaml and Lean tools on PATH:

```powershell
./scripts/drivers/CheckQecPlan.ps1 `
  -Source compiler/test/fixtures/translation/AllocationBounds.qppm `
  -BuildDirectory _build_m5_return -CheckResources `
  -Parameters @{ n = 3; e = 3 } -SyntaxBudget 128 -CallFuel 32
```

The command checks current source/QEC files, then constructs `resource_files_checked`.
`-Tables @{ tSynth = @(1, 2, 4) }` supplies explicit finite tables; their interpretation is
zero outside the supplied entries. The exact environment is recorded in the proof. The
command was tested end to end with scalar and table arguments. An initial table-serialization
type error in the new script was fixed and the complete command rerun successfully.

## Remaining finish line

The subsequent [Lookup and compact-evidence audit](COMPACT_ARTIFACT_CHECKPOINT.md) adds a
global-input-separated native replay, repairs two actual-source reader omissions, and proves
shared-plan serialization equality on three existing examples. The full Lookup certificate
remains unaccepted after a memory-limit failure. This does not discharge any of the three
general exit criteria below or raise the 95% estimate. Its staged source/parser association
now has a kernel-checked certificate against the current renamed-input source file; target
and resource certification remain open. Historical Lookup fixture regeneration
also remains a release blocker, including its nominally source-only exporter.

The subsequent common-offset checker repair preserves the parent-count soundness theorems
and closes all 12 emitted-extraction rejections on Lookup's actual exported target AST.
A minimized relocated-alias gadget now passes all 37 artifact gates, and the existing
uniform loop/call resource proofs and extraction mutation audit rebuild successfully.
Lookup's combined native-plan gate still rejects and its target-text proof still exceeds
the simplifier budget. These are explicit remaining artifact blockers, not a claim that
the full Lookup certificate or the full release matrix passes.

Subsequent repeated-summary repair: Lookup's combined native-plan gate now passes all nine
passes. The remaining allocation and prepared-port failures were the same missing coefficient
comparison, repaired once in the shared inequality checker with a universal soundness proof.
The actual repeated-call regression passes all 37 artifact gates; eight arithmetic controls
include insufficient-capacity refusals. Current native source/target/plan exports match the
accepted data, and all seven resource artifacts regenerate unchanged. `LookupNative` is an
explicitly partial certificate connected to `LookupSource`, not a complete file certificate.
The target-text prototype still exceeds the 8 GB kernel limit. This supersedes the native
rejection status above without closing target text, generic composition, service accounting
or release closure; see [the detailed artifact checkpoint](COMPACT_ARTIFACT_CHECKPOINT.md).

Update 2026-09-18: ordinary-call window composition is now proved from the checked native
cursor equation and a newly enforced placement-independence condition on summary widths.
The active-rank variant also supplies the local recursive-call rule. The actual emitted
`helper()` call has uniform decoding and allocation proofs in `ResourceComposition.Calls`;
the arbitrary callee induction hypothesis is discharged for this actual body. These results
do not yet construct the induction for every native plan or establish all recursive guards.
See [the call-summary update](CALL_SUMMARY_CHECKPOINT.md).

The complete native test suite passes, including the new 80 constructor-refusal controls;
the four resource artifacts regenerate unchanged. The full release-script attempt stops at
the first actual Lookup replay: its local `ctlW` shadows the global capacity `ctlW + 1`.
The existing `global_capacity.exe --refuse-source` regression confirms the correct refusal
on that exact source. The release matrix still treats it as positive. Preserve the safety
gate and resolve the source/fixture expectations before claiming the matrix passes. Later
release steps have not run, so this is a known blocker, not a claim that it is the only one.

The [physical-capacity follow-up](LOOP_RESERVATION_CHECKPOINT.md) now expands these same
address-space certificates into a checked QEC physical-qubit reservation, including full
encoded delivery blocks and explicit ordinary workspace. Loop, LP2/CCZ and table-spike
artifacts give 235, 30 and 36 qubits. The public resource command checks the derived theorem;
private-service storage and work remain outside that bound. The accompanying shared native
loop-extent fix and its uniform Lean coverage theorem repair a public-QEC name-based
underallocation. The full native suite and all six saved resource regeneration checks pass.
The [registered release follow-up](CORPUS_RELEASE_CHECKPOINT.md) makes all 51 QPPM outcomes
and stages explicit, refreshes 17 stale QEC data-capacity headers and passes the full native
suite. All 34 compiled positive QEC artifacts are fresh; two original Lookup positives still
refuse. The LP2/CCZ actual system certificate joins its QEC reservation to five factory-private
qubits and verifies 35 qubits, 6000 ns and the complete six-axis work vector for that profile.
It rejects the insufficient 30-qubit budget and a deleted factory workspace. Other protocols'
service connections and the full system release matrix remain open.
The general finish line still consists of:

1. **Uniform admission/composition:** derive acceptance for every declared valid parameter
   environment from the symbolic native-plan checks, including table-dependent loops and
   recursive frames. The new producer removes the need for users to construct histories at
   individual instances; it does not prove universal success of that producer.
2. **Complete claimed resource vector:** join selected extraction, rotation, factory and
   decoder service manifests to the independent emitted counters. Keep the four address-space
   bounds separate from the now-derived physical block expansion, service work and timing claims.
3. **Release closure:** run the complete fixed release matrix with the combined endpoint and
   publish its precise parameter/profile assumptions and explicit refusal cases.

No new quantum replay, noisy-fault-tolerance proof, geometry theorem or scheduler is required.
The initial instance-certification checkpoint moved the estimate from 93% to 94%; the later
uniform-loop result moved it to the current **95%**, with ±15 percentage-point uncertainty.
The call-summary update retains that estimate. No production-source misallocation was found
in the call-summary audit; the constructor defect and release blocker are described above.
