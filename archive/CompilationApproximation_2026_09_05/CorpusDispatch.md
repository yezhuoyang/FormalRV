# Corpus-driven structural dispatch

This continuation adds generated measurement, parameter-branch and `forRangeH` admissions,
plus one saved-artifact endpoint for all admitted programs. It does **not** complete full
Examples or Shor program verification.

## New checked results

`GeneratedConstPrepCorrect.lean` applies the same frontend to the actual parsed source and
saved target bodies of four gadgets:

| Saved artifact | Gadget | Admission |
| --- | --- | --- |
| `Audit/CainXu2026/CainXu2026.qppm` | `cPrepConst` | `base+n ≤ D < dim` |
| `Audit/GidneyEkera2021/GE2021.qppm` | `cPrepConst` | `base+n ≤ D < dim` |
| `Audit/Gidney2025/Gidney2025.qppm` | `prepConst` | `3*n ≤ D < dim` |
| `Examples/Shor/Shor.qppm` | `prepConst` | `base+2*n+1 ≤ D < dim` |

These are parametric whole-gadget compilation theorems, including both parameter-branch
arms and all loop iterations. The client proves generated arithmetic and actual allocator
comparisons. It supplies no target quantum theorem, frame proof or handwritten packet tree.
The Ekera result reuses the Cain–Xu proof after checking both parsed bodies agree.
The nonvacuity witness uses width 3 and mask 5, exercising both branch arms.

All four results have zero compiler error. They conclude successful execution of the saved
gadget body and a zero-error quantum-channel comparison on the explicit clean pool `[D]`.
They are **not** proofs of the enclosing Shor programs, all saved specification columns,
or every imported gadget. They do not add missing source specifications.

`GeneratedMeasurementAdmission.lean` replaces manual packet composition for the actual
Gidney `gQftStage` source body with generated H/measurement admissions. This theorem concerns
the compiler intermediate output; it does not yet certify that stage's printed measurement
representation or the subsequent feed-forward QFT.

`GeneratedBranchLoop.lean` proves a nonzero bound for a parameter branch inside `forRangeH`:
the truncation arm has error at most `n * 2π / 2^k`; the identity arm is exact. It also
checks rejection of a missing callee in an unexecuted branch and distinguishes changed
logical-record destinations. The branch reserves both arms and restores the incoming record
map, as the actual allocator does.

## Shared saved-file and source-spec interface

`ProductionArtifact.allocation` runs the existing synthesis, call scoping and record
allocation operations. `Generated.correct_artifact`, `.exact_source_artifact` and
`.approximate_source_artifact` transport the generated certificate to a saved artifact after
an equality check on the resulting allocated `Circ`. Failed allocations are insufficient:
the generated admission must separately prove successful execution.

The source-spec endpoints reuse the existing QParamSpecPPM emitter and transport theorem.
They retain `compiler error + continuity * source error`. The source theorem and explicit
input-locality/budget obligations remain visible premises; they are not inferred from a
successful generator or from the eight printed `verify` labels. Matching parsed rows and
definition environments remains necessary when claiming a particular saved specification.

`ProductionReflection.production_unit` uses the existing checked source parser, saved target
parser and reflection instances to select one actual gadget pair. It avoids reflecting entire
Shor libraries for a local proof. Reflection produces data, not proof evidence. The existing
snapshot helper tracks the source and target paths, including transitive `.prog` imports.

## Coverage evidence and remaining work

`CensusProductionCoverage.lean` traverses `SourceSpecs.corpusUnits`, including every source
gadget and program. The initial run completed all **22 mapped files / 352 file-unit pairs**:
206 normalized syntax matches, 142 differences, two missing saved units, and two source compiler
refusals in the freshness-checked run. The missing units are GE2021's `mulInPlaceConst` and
`holdCtrl`; the emitter can omit unreachable imports, so absence alone is not a defect. Differences
can arise from allocation spelling or prepasses, so this is **not** a count of bugs or proofs.
The two refused roots are normal and exercise Shor, whose control-lowering prepass still needs
to be connected to this producer.

The census also lists 43 target-only gadget entries: 21 controlled twins in each Shor variant
and one reverse gadget in exercise Grover. These require their prepass provenance. It reports
direct obstacles per unit and does not infer transitive program admission.
It found retained classical controls in 41 file-unit pairs, mixed pending boundaries in 16,
descending loops in 13, embeddings in 11, and synthesis inside coherent runs in six. These
counts overlap. An empty obstacle list still requires actual generated obligations and proofs.

`production_coverage_report.py` runs the census against the private snapshot, checks input
stability and checkout hashes, and lists Examples artifacts outside the shared map. Negative
fixtures, standalone PPM examples and the LP2 variant must remain visible; the report does not
silently count them as proved or invent source mappings for them.

A further saved-file boundary matters for measurements: the printer spells a source `.meas`
as a single-Z `.measP`, which runs the clean-syndrome parity circuit. Their allocated syntax
is different. `MzArtifactChannel.measurement_z_channel` already proves their channel relation,
but this needs integration into saved-artifact production. The strict allocator comparison
deliberately does not certify that boundary by syntax alone.

The remaining priorities are open-run accumulation through arbitrary mixed sequences,
retained-classical invariant propagation, structural descending loops and embeddings, and
synthesis-aware mixed runs. Full saved-row claims additionally require definition/row matching,
symbolic error ceilings, outcome and resource columns, and the printed SSA checks. No `.prog`
or `.qppm` artifact was rewritten in this continuation.

## Validation

The reproducible aggregate is `ReusableCompilation`; the milestone validator is now
`python validate_checked_calls.py --milestone corpus-dispatch`. The prior successful
generated-obligation checkpoint is preserved as `ReusableCompilation.before-corpus-dispatch.*`
and `GeneratedObligations.before-corpus-dispatch.validation.json`.

Final aggregate and input-freshness results are recorded in `CorpusDispatch.validation.json`.
The independent corpus census evidence is `ProductionCoverage.json` and `ProductionCoverage.tsv`.

**Passed at 2026-09-08 03:59:23 UTC:** 9,114 aggregate jobs, all 47 milestone exports accepted
by the standard-axiom guards, and all 901 actual target inputs matched the checkout. The broader
1,920-input manifest also matched both checkout and private snapshot, with no discrepancies.
The final census independently completed with stable inputs and matching checkout data hashes.

The first aggregate also passed Lean, but its freshness report correctly rejected two edits made
during that build: the SSA-consistent regression and the explicit parameter-header checks. That
build and report are preserved as `ReusableCompilation.corpus-phase1.*` and
`CorpusDispatch.phase1.validation.json`. The final result follows a refreshed snapshot and rebuild;
no proof-input mismatch was waived.
