# Generated retained frames and source outcome transport

The automatic saved-program producer now accepts resource-free retained conditionals made
from X/Z frames, sequences and nested retained controls. `RetainedFramePacket.recognize`
constructs a syntax certificate; its source execution, actual allocation, local frame
application and resource capsule are proved once. Clients do not supply channel equations.
Both public controls and data operands must fit below the protected-resource boundary.
Public record addresses remain unshifted. The private cursor and record map are unchanged.

The source and target perform the same conditional channel. Their junk map is identity,
including on coherent inputs. This avoids introducing an extra dephasing map for a branch
that allocates no resources. It does **not** extend that claim to conditional Hadamard/CX/T
gadgets that do allocate resources. Those still need guarded composition and its invariants.
The Z case follows the existing source and frame interpreters' `Rz(-pi)` representation.

`ProductionFrontend` dispatches retained frame regions through this shared rule. Existing
sequence, loop, call, saved-output and allocator checks do the enclosing work. The printed
measurement bridge therefore composes automatically with a local conditional X reset.
`RecordedReadout` now imports the shared single-Z theorem instead of the Primer example;
its existing theorem statements are unchanged.

## Actual saved examples

`GeneratedRetainedFrames` uses parsed source and saved gadget bodies for:

- `Examples/Primer/primer.{prog,qppm}`: `mz`.
- `Audit/Vanilla/Shor.prog` and `Examples/Shor/Shor.qppm`: `measurePhase`.
- `Audit/Gidney2025/Gidney2025.{prog,qppm}`: `mzDescending` and `ventCorrectAt`.

All four compilation theorems retain symbolic parameters, including loop counts and strides.
They use the ordinary saved-program builder. The only client proofs are parameter/header
pins and scalar address checks. Each has an inhabited nonempty instance. These are whole
gadget compilation results, not claims that the enclosing Shor algorithms or complete saved
specification rows are proved.

`RetainedFrameRegression` truncates a parametric rotation before measurement/reset. The
generated compiler error is bounded by `4 * RzTruncationPacket.error k = 8*pi/2^k`, charging
both source measurement amplification factors. A concrete admissible instance has a strictly
positive bound. Changed controls, changed frame axes and missing local frames have generated
conditions provably false. In particular, the source's X correction cannot be silently dropped.

## Reusable quantum and outcome endpoint

`ScopedOutcomeTransport` derives resource transparency from the same capsule's frame theorem
and interpreted read-wire bounds. It reuses the actual Born-readout continuity theorems from
`OutcomeTransfer` and `OutcomeForget`. No target outcome theorem or resource-transparency
oracle is a client premise. The explicit remaining conditions concern:

- the initial clean VM pool;
- actual outcome read wires lying below the protected-resource boundary;
- a well-formed written probability tolerance;
- that tolerance bounding the derived readout factor times compiler error and input norm.

The input norm and readout amplification are not silently replaced by one. These checks run
under the source row's existing binders and outcome guard.

`ProductionSavedOutcomes` adds `Generated.semantic_exact_source` and
`Generated.semantic_source`. Each combines the generated compiler certificate with already
proved source quantum and outcome columns, producing both columns for the **same actual
saved execution**. The exact-source form is the usual entry point. The approximate-source
form preserves both inherited errors:

```
quantum target error     = compiler quantum error + continuity * source quantum error
probability target error = compiler probability error + source probability error
```

The existing `SpecErrorEmission.block` and `combine` build these target expressions. The
quantum continuity check retains the junk/reset factor required by the existing semantics.
This extension establishes outcome transport for all generated plain capsules, including
previously supported coherent runs and the new retained-frame fragment.

`ProductionReviewedOutcomes.Generated.reviewed_prog_source` connects these results to the
existing `SpecErrorReflection.Reviewed` certificate for a reparsed target row. It reuses the
original `.prog` quantum and outcome proofs even though source and PPM resource columns
differ. Clause equality and equality of the complete source postcondition pin the source
semantics **including its approximation error**. The conclusion concerns the actual reviewed
target quantum/probability expressions and retains all eight written obligation names.
Those names are not claimed to prove the separate classical/resource/SSA meanings.

`ReviewedOutcomeRegression` shows why the extra source error pin matters: the existing
`SameClauses` relation alone accepts a dropped approximation annotation. The new source
postcondition equality rejects that change, and the reviewed probability recurrence rejects
dropping an inherited probability error.

## Validation

**Passed at 2026-09-08 18:50:01 UTC:** 9,141 aggregate jobs, all 63 milestone exports
accepted with standard axioms only, and all 928 actual target inputs matched the checkout
and private snapshot. There were no missing/rejected exports, missing target inputs or
unresolved literal input paths. Results are in `RetainedFrames.validation.json`.

The broader manifest covers 2,196 inputs. `Audit/Hoare.lean` changed in the checkout outside
the actual target dependency closure. This discrepancy remains in the report and in
`ReusableCompilation.source-check.json`; the entire broader checkout is not claimed
unchanged. No target-input mismatch was waived, and every private-snapshot input matched.

The first aggregate, before adding the reviewed-row adapter and its regression module,
passed 9,139 jobs and is preserved in `RetainedFrames.core-aggregate.build.log`. The reviewed
extension was then snapshotted, built into the aggregate, and included in final validation.
The symbolic repeated-call module took 533 seconds in the aggregate: checking cost remains
material even though clients supply only generated syntax/address obligations.

The prior passing printed-measurement checkpoint is preserved as
`ReusableCompilation.before-retained-frames.*` and
`PrintedMeasurement.before-retained-frames.validation.json`.

Reproduce with `snapshot_reusable.py <private-directory>`, a private
`lake --no-cache --rehash build FormalRV.Audit.CompilationApproximation_2026_09_05.ReusableCompilation`,
then `snapshot_reusable.py --verify` and `validate_checked_calls.py --milestone retained-frames`.

## Still open

Full Examples/Shor coverage is not established. Resource-allocating retained conditionals
(including Cain/Xu's conditional CX readout) still need automatic guarded production and
invariant checks. Descending/embedding dispatch, reverse/control prepass provenance,
synthesis inside merged runs and automatic symbolic error ceilings also remain.

The generic endpoint now covers quantum and probability columns together. Classical-support
columns, resource bounds, SSA checks and every saved verification directive are not thereby
proved. Existing saved rows must still be connected to the emitted expressions and discharged
through their full obligation interface; no `.prog` or `.qppm` was rewritten in this milestone.
