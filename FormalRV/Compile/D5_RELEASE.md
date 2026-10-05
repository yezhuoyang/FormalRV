# D5 release record

D1–D4 are closed. D5 remains open until every row below has executable evidence.
The fixed inventory is `Examples/CORPUS_MANIFEST.tsv`: 36 required positives, nine
historical controls and six required source refusals. No positive is downgraded to a sample
or relabeled unsupported. The scope and trust boundary are in [VERIFIED_WORKFLOW.md](VERIFIED_WORKFLOW.md).

This is a dated record of the September 2026 release work. The reproduction below no longer
runs as written:

- 17 of the 51 sources listed in `FormalRV/Examples/CORPUS_MANIFEST.tsv` are not in the tree
  (for example `ContractedExtraction/Addressed.qppm`, `GlobalCapacity/LookupInputs.qppm` and
  the `SourcePasses/Current/*.qppm` pair).
- The Lean modules `FormalRV.Examples.GlobalCapacity.Audit`, `CallSummaries.Audit` and
  `CodeSelection.Audit`, and the script `ReviewQecExamples.ps1`, are retired to
  `archive/broken_2026_10_03/` (see [archive/README.md](../../archive/README.md)).
- The `_build_m5_return` build directory has been deleted.

## Reproduction

From the repository root, with the pinned Lean/OCaml tools available:

```powershell
$env:LEAN_NUM_THREADS = '2'
./scripts/drivers/TestQecRelease.ps1 -BuildDirectory _build_m5_return
Push-Location compiler
dune exec --build-dir _build_m5_return test/qec_corpus.exe -- ../FormalRV/Examples --manifest ../FormalRV/Examples/CORPUS_MANIFEST.tsv --check
dune exec --build-dir _build_m5_return bin/main.exe -- lower ../FormalRV/Examples --manifest ../FormalRV/Examples/CORPUS_MANIFEST.tsv --check
Pop-Location
lake build FormalRV.Examples.GlobalCapacity.Audit FormalRV.Examples.CallSummaries.Audit FormalRV.Examples.CodeSelection.Audit FormalRV.Examples.PauliLadder
./scripts/drivers/TestQecPlanWorkflow.ps1 -BuildDirectory _build_m5_return
```

`TestQecRelease.ps1` invokes the public verifier for every positive in family mode. It writes
a separate report directory per run and records each failure without silently trying a weaker
mode. `-Source @('Cuccaro/cuccaro.qppm')` selects a registered subset for diagnosing a failed
row; a passing subset is not a passing release. Generated proof files are checked directly,
including their independent source/QEC file reads. Compact export shares data and checks text
in chunks; it does not replace the Lean kernel with native evaluation.

The native corpus command recompiles all required positives and compares them with saved
artifacts in their declared raw/census formats. It also checks all six exact refusal prefixes.
It preserves the nine historical controls rather than rewriting them. The system command
keeps all 27 ordinary downstream regression inputs; its result is not a universal system
resource theorem. The broader `ReviewQecExamples.ps1` additionally checks specialized fixture
exports and saved system readers.

## Proof export performance

The Cuccaro release input exposed repeated full record/port histories inside allocation-state
snapshots. Explicit `--compact` now shares those typed fields and callee bodies as ordinary
Lean definitions. Metadata sharing first shrank its export from 12,184,642 to 3,948,603 bytes.
Profiling then found that parsing one unshared DJ target term took 50 seconds. The final
compact format also shares top-level source, target and normalized-source program trees;
Cuccaro is 4,289,602 bytes (about 65% smaller than the original) with much shorter terms.
The QEC bytes did not change. Default export formatting remains stable. Three generated `MetadataShared.same_data`
proofs establish definitional equality with the original native plans, with no axioms. Six additional `FileData.source_same` /
`target_same` checks establish equality of the shared file ASTs, also without axioms.
Four existing explicit-compact fixtures were regenerated; all four QEC hashes stayed identical.
The metadata-stage compact/alias/call fixtures and `GeneratedGraph` build successfully
(4018 jobs), including their mutation checks (`shared-metadata.log`). The subsequent shared
program-tree fixtures and complete `GeneratedGraph` rebuild also pass (4018 jobs), recorded
in `compiler/_scratch/d5-release/shared-programs.log`.
The public driver uses this compact representation and no longer evaluates a redundant native
resource preview. `DJ/DJLegacy` then exposed a real driver limit: after the artifact checks,
Lean terminated with `stack_space_exception` during expression equality. The driver now
passes `--tstack=131072`, the same bounded stack used by the saved-artifact readers, while
retaining the 8 GB memory cap and all kernel/axiom gates. The exact failed proof is being
rechecked in `compiler/_scratch/d5-release/ex-dj-stack.log`: the exact failed proof now
passes (exit 0), including `resource_family_checked`, `family_files_checked` and all clean-axiom
checks. This supersedes the initial stack failure without changing the generated proof.
The separate compact `ArtifactMeasurement` instance certificate also passed.

The next profile isolated the generated `GlobalCapacity/LookupInputs` data section
(`LookupDataProfile.lean` in the release scratch folder). Its text-normalization leaves now
use reflexivity against the proposed rows; `Lean.addDecl` still kernel-checks the full
`normalize raw = rows` proposition. This removes the intermediate recursive decidable-equality
witness without trusting native evaluation. On the same data section, reported kernel checking
fell from 106 to 67.2 seconds (`lookup-data-profile.log` / `lookup-data-reflexive.log`, both
exit 0). This is a section-level profile, not an end-to-end certificate speedup. The existing
`CompilerExport.TextChunks` controls rebuild successfully (3646 jobs), including actual
command rejection for changed preparation and missing instructions, plus indentation,
duplicates, comments, CRLF, Unicode, empty input and absent final newline checks. All axiom
checks pass (`reflexive-text-controls.log`).

Explicit compact exports now read `actualTarget` independently with
`artifact_line_text_def` and transport the already-checked target certificate through exact
file equality. The second, unused normalization certificate has been removed. Freshness
compares character lists before invoking string injectivity, avoiding expensive UTF-8
construction when rejecting unequal files. The changed-preparation probe is rejected by
Lean at `target_file_fresh` (`fresh-bytes-mutation.log`, exit 1); this is a direct kernel
recheck, not the public hash preflight. The earlier whole-string mutation run was interrupted
because of its slow rejection path and is **not** counted as a rejection test. Its scratch
QEC was restored. The exact public family check passes (`fresh-bytes-exact.log`); a normalized
public check also passed before the character-list refinement (`fresh-normalized-direct.log`).
Four saved compact proofs were regenerated with unchanged QEC hashes.

`LookupInputs` then reached the native-plan gate and exceeded the unchanged 8 GB kernel cap.
Compact exports now check the nine existing passes separately: coverage, reservations,
measurements, calls, headers, operands, records, allocation and port bounds. Each stage
rewrites with the preceding proved result; the public combined predicate is unchanged.
These generated lemmas are consumed by that predicate, not additional assumptions or new
milestones. The native compact tests and the final regenerated extraction/call/loop/resource
fixtures pass (4017 jobs, `pass-chunks-fixtures.log`). Full Lookup certification is being
retried with the final text layout in
`c1ec88f63508490e99a3f2bdabfc3ea3/results.json`; its memory failure is not yet closed.
The preceding staged-pass retry used the obsolete text layout and was deliberately stopped.

Concurrent Dune launches also stalled during two release rows. The public driver now builds
the exporter separately, runs the built executable directly, and serializes that shared
build/export phase with a mutex keyed by the build directory. Lean checking remains independent.
The direct public exact/normalized checks pass; the interrupted infrastructure attempts remain
failed in their original reports. They are not semantic rejections.

## Historical controls and intended checks

| Manifest control | Rejection evidence |
| --- | --- |
| `CallSummaries/Before/custom_family.qppm` | `CallSummaries.Audit.frozen_collisions_refused`, under its recorded custom-family configuration |
| `CodeSelection/Before/api_code_override.qppm` | `CodeSelection.Audit.wrong_code_refused`, against the saved wrong-code QEC |
| `GlobalCapacity/Captured.qppm` | `GlobalCapacity.capture_refused` and `historical_surface`, against `Before/Captured.qec` |
| `GlobalCapacity/Before/CallResourcesCaptured.qppm` | `GlobalCapacity.historical_call_resources_refused`, reading the saved QEC directly |
| Five Pauli axis/wire/bound/polarity/argument controls | `PauliLadder.wrong_artifacts_are_refused` and `wrong_artifacts_are_real_and_different`, at the source-to-QPPM boundary |

These are different checker boundaries. In particular, the five Pauli controls are wrong QPPM
artifacts of their original source; compiling them successfully to QEC is not a compiler bug.

## Current evidence

- QEC freshness: **36/36 pass**; all six required refusals have the expected diagnostic.
  `compiler/_scratch/d5-release/freshness.log` records zero unexpected refusals and zero changed
  positive artifacts. No generated source-tree artifacts needed replacement.
- Full family matrix: running; **17/36 distinct positives pass**. The fixed per-source
  checklist below records the completed evidence; overlapping runs are counted only once.
  The initial Cuccaro check was
  deliberately interrupted after 524 seconds to rerun with shared metadata. The intermediate
  Cuccaro run and the initial DJ run were subsequently interrupted for the shared-program
  format; neither interruption is a semantic rejection or a passed row. The current
  Cuccaro/DJ rerun is recorded separately in
  `compiler/_scratch/d5-release/8fcf57efd857464b9e1e5a10647c1f02/results.json`. Main results are in
  `compiler/_scratch/d5-release/4a607b3580aa4361988cd2642097c7e5/results.json`.
  A separate 17-row batch of smaller positives is running in
  `compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/results.json`.
  These overlapping reports must be combined by source identity, not by adding their counts.
  The shared-program Cuccaro run subsequently failed after 1786 seconds at the old default
  Lean stack limit; it had started before the driver fix. Gidney's old-default-stack run
  was deliberately stopped after this confirmed failure. Both are being checked with the
  corrected stack setting and optimized text leaves in
  `compiler/_scratch/d5-release/2b90ea3d656946c5af1b7d46217a6155/results.json`.
  Neither is counted as passed, and the old run reports remain intact.
  `DJ/DJ` subsequently passed its native artifact checks but failed at
  `workflow_target_fresh` with the old mismatched text representations and recursion limit.
  The final exporter uses the same balanced line representation for embedded target text
  and both independent file reads. The large DJ freshness reproduction now passes both
  equalities and clean-axiom checks (`dj-aligned-freshness.log`); that isolated check does
  not count as a full DJ certificate. The final public family check and regenerated
  extraction/call/loop/graph fixtures also pass (`aligned-fresh-exact.log`,
  `aligned-fixtures.log`, 4017 jobs). An independent copy with preparation changed from
  `|+>` to `|0>` fails the final reader's kernel equality proof (exit 1, precise `rfl`
  failure in `aligned-preparation-mutation.log`). Empty, duplicate, Unicode, CRLF and no-final-newline
  reader controls pass (`aligned-text-controls.log`, 3646 jobs).
  Four obsolete text-layout runs were deliberately stopped; exact process/proof identities
  are recorded in `obsolete-text-runs.json`. Their original failed reports remain intact.
  Final-format Cuccaro, large DJ, Lookup, Grover and Primer retries are in
  `c1ec88f63508490e99a3f2bdabfc3ea3/results.json`.
- Historical control modules: **all nine controls pass**, including the new direct saved
  call-capacity rejection. The four modules build successfully (4181 jobs);
  `compiler/_scratch/d5-release/release-axioms.log` records clean checks for the controls
  and public resource endpoint, using only standard axioms.
- The initial 27-input system check was stopped while still on Cuccaro after more than
  50 minutes; its first two rows passed. It is separately logged in
  `compiler/_scratch/d5-release/system.log`. A separate Cuccaro profile in
  `system-profile.log` measures 10.8 CPU seconds lowering `ccMAJ`, 13.3 seconds placing
  releases and 60.8 seconds computing its release horizon. This is a performance finding,
  not evidence of a wrong resource result. `include_release_completion` now folds maxima
  starting at the known final clock, retaining the original loop/guard completion analysis;
  repeated physical endpoint pairs are cached within that calculation only. The seeded
  profile reduced the `ccMAJ` horizon from 60.8 to 51.2 CPU seconds; this is a modest local
  improvement, not an end-to-end performance claim. The clock suite passes, including
  18,750 evaluated old/new comparisons over symbolic endpoints, guards and zero/nonzero
  loops (`cached-clock-tests.log`). Resource scheduling, guarded scheduling and surgery
  completion regressions also pass (`release-schedule-tests.log`, before the cache-only
  addition). A direct-binary 27-row rerun is recorded in `system-seeded.log`; the full
  system matrix has not passed. That binary predates the other task's subsequent optional
  transfer/idle-bandwidth work. It was deliberately stopped after a tested scheduler fix
  became available: a shared analysis budget and cached callee bodies avoid repeated
  expansion, preserving the original schedule on the existing unsupported fallback.
  `system-scheduler.log` records the fresh-binary 27-row rerun; no full pass is claimed yet.
  The stopped process identity is saved in `superseded-system-process.json`.
- Pruning removed five unconsumed wrappers (417 lines), in addition to the first 71-module
  cleanup. No project import targets are missing and no retained module imports a removed
  wrapper. See [the pruning record](../../docs/history/compile/PROOF_PRUNING_2026_09_19.md).

An attempted simultaneous native test run encountered Dune's `RPC server not running` error;
that invocation is not a pass. The coordinated native suite subsequently passed
`dune runtest --build-dir _build_resource_continuation -j 8` (exit 0), logged in
`compiler/_scratch/multicode_runtest_final.log`. It used the exporter snapshot before the
last shared-program formatting refactor. The later exporter changes have separate compact
regression/kernel-equality evidence above; this distinction is not a claim of a later full
native rerun. The coordinated root VM run passed all 892 existing methods, with four new
mapped integration methods passing separately and again in an isolated temporary build.
Those mapped tests do not extend the single-code Lean certificate claim.

The family theorem assumes QPPM algorithm correctness and a producer-certified execution.
It covers arbitrary natural scalar/table environments, selected code identity, local protocol
contracts, instruction coverage, and four-space/physical reservation bounds. It does not add
fault-tolerance, execution-completeness, optimal-peak or private-service timing claims.

The endpoint is unchanged: finish this matrix, resolve its failures, publish the results,
and stop. More semantic proofs are not an additional release requirement.

## Fixed positive checklist

This snapshot counts completed family checks only; pending includes uncompleted retries.
Passed report entries were checked against the current source hashes and, where recorded,
proof hashes. The separately rechecked `DJ/DJLegacy` proof is documented above.

| Source | Family certificate | Evidence |
| --- | --- | --- |
| `AutomaticRenaming/nested.qppm` | Passed | [log](../../compiler/_scratch/d5-release/4a607b3580aa4361988cd2642097c7e5/01-nested.log) |
| `ContractInputs/parallel_frames.qppm` | Passed | [log](../../compiler/_scratch/d5-release/4a607b3580aa4361988cd2642097c7e5/02-parallel_frames.log) |
| `ContractedExtraction/Addressed.qppm` | Passed | [log](../../compiler/_scratch/d5-release/4a607b3580aa4361988cd2642097c7e5/03-Addressed.log) |
| `ContractedExtraction/Maintenance.qppm` | Passed | [log](../../compiler/_scratch/d5-release/4a607b3580aa4361988cd2642097c7e5/04-Maintenance.log) |
| `ControlScope/Rotation.qppm` | Passed | [log](../../compiler/_scratch/d5-release/4a607b3580aa4361988cd2642097c7e5/05-Rotation.log) |
| `Cuccaro/cuccaro.qppm` | Pending | Release matrix |
| `DJ/DJ.qppm` | Pending | Release matrix |
| `DJ/DJLegacy.qppm` | Passed | [log](../../compiler/_scratch/d5-release/ex-dj-stack.log) |
| `Gidney/gidney.qppm` | Pending | Release matrix |
| `GlobalCapacity/LookupInputs.qppm` | Pending | Release matrix |
| `GlobalCapacity/Renamed.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/02-Renamed.log) |
| `Grover/Grover.qppm` | Pending | Release matrix |
| `Grover/GroverLegacy.qppm` | Pending | Release matrix |
| `Lookup/Lookup.qppm` | Pending | Release matrix |
| `Lookup/LookupLegacy.qppm` | Pending | Release matrix |
| `MeasAdder/MeasAdder.qppm` | Pending | Release matrix |
| `MeasAdder/MeasAdderLegacy.qppm` | Pending | Release matrix |
| `ModMult/modmult.qppm` | Pending | Release matrix |
| `Pauli/Pauli.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/03-90_Pauli.log) |
| `PauliCall/PauliCall.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/04-94_PauliCall.log) |
| `PauliCond/PauliCond.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/05-93_PauliCond.log) |
| `PauliLoop/PauliLoop.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/06-92_PauliLoop.log) |
| `PauliSeq/PauliSeq.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/07-91_PauliSeq.log) |
| `Primer/primer.qppm` | Pending | Release matrix |
| `QParamPPM/DJ.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/09-10_DJ.log) |
| `QParamPPM/ZZmerge.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/10-20_ZZmerge.log) |
| `QParamPPM/LoopMerge.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/11-30_LoopMerge.log) |
| `QParamPPM/GadgetLoop.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/12-40_GadgetLoop.log) |
| `RecursionAdmission/Helper.qppm` | Passed | [log](../../compiler/_scratch/d5-release/fe4d17e7ef814d788b7e7cbf35553d81/13-Helper.log) |
| `ResourceComposition/MultiLogical.qppm` | Pending | Release matrix |
| `ResourceComposition/Table.qppm` | Pending | Release matrix |
| `Shor/Shor.qppm` | Pending | Release matrix |
| `Shor/Shor_LP2.qppm` | Pending | Release matrix |
| `Shor/ShorLegacy.qppm` | Pending | Release matrix |
| `SourcePasses/Current/LoopMerge.qppm` | Pending | Release matrix |
| `SourcePasses/Current/GadgetLoop.qppm` | Pending | Release matrix |
