# Generated proof for saved single-Z measurements

The shared producer now recognizes the saved spelling `measure Z q[q] -> c[r]` for a
source `.measure q r`. It reuses the existing clean-syndrome channel proof, factored from
`Examples/Primer/MzArtifactChannel.lean` into `QParamSpecPPM/SingleZMeasurement.lean`.
The old example theorem keeps its signature and delegates to the shared theorem.

This is a local semantic compilation rule. It cannot be an unconditional target-association
rewrite: the parity circuit requires a clean syndrome and separation of the data, record and
syndrome addresses. `SingleZMeasurement.packet` proves the actual allocator result, the
channel equality on that clean domain, and the capsule contract. It returns the syndrome
clean, preserves the private cursor/map, and carries zero new error with the original
measurement amplification bound. `Capsule.target_congr` transfers all existing resource,
frame and error obligations across such a clean-domain channel equality.

`ScopedPacketProducer.Checked.printedMeasure` and `ProductionDraft.printedMeasure` expose
only generated address, placement and interval conditions. Clients supply neither a channel
equality nor a manually assembled proof tree. The source record is retained as declared;
the rule does not consume another private measurement slot. Source record SSA remains part
of source validation. Private resource allocation is governed by the existing scoped allocator.

The enclosing saved output now guides mixed-sequence children. `TargetSequenceCut` finds
the boundary by the compiled left child's outer statement count. It treats loops, calls,
conditions and placement bodies as opaque atoms. This is only a dispatch heuristic: both
children still need their generated proofs, and the enclosing actual allocator comparison
remains mandatory. An incorrect split cannot certify a program. Unsupported differences can
still result in a failed build or unprovable conditions.

The split implementation retains existing AST subtrees. A first list-based implementation
repeatedly flattened and rebuilt prefixes while Lean reduced nested draft projections.
Profiling identified that cost, and the structural split removed that source of repeated
work. The complete symbolic loop module passed in 414 seconds in the focused build. This
is still a material elaboration cost; cheap verification of the entire Shor corpus is not
claimed. The proof is generated without unrolling the loop parameter.

`ProductionSavedFrontend.build` runs the original source compiler and the actual saved
program/library synthesis and scoping, then uses the same `ProductionFrontend.buildDraft`.
Its `correct` theorem relates that actual saved execution to the original source execution.
Its `exact_source` and `approximate_source` endpoints reuse the proved source specification
and the existing spec emitter. The target quantum assertion includes compiler error plus
explicit continuity times inherited source error. The continuity requirement includes the
existing source-comparison-state reset factor; it is not silently assumed to be one.

## Regression scope

- `GeneratedPrintedMeasurement` parses the actual `gQftStage` source and saved gadget in
  `Audit/Gidney2025/Gidney2025.{prog,qppm}`. Its Hadamard, local frames and final printed
  measurement are proved through the ordinary automatic call producer. All parameters remain
  symbolic. The client supplies only library/header pins and address/interval arithmetic.
- `GeneratedPrintedLoop` repeats that same parsed gadget in a symbolic loop with disjoint
  data and retained-record ranges. It checks fresh private intervals and syndrome return
  across iterations, including an inhabited two-iteration case and the empty loop.
- `GeneratedPrintedRegression` drops a parametric rotation on another data wire before the
  printed measurement. Its bound is at most `2 * RzTruncationPacket.error k = 4*pi/2^k`.
  The extra factor is the existing measurement amplification bound. A concrete admissible
  instance has a strictly positive bound. Changed axes, changed records and data/record
  aliasing are rejected by proving their generated conditions false.

`PrintedMeasurementData` separates parsing from producer imports so ordinary compiler-proof
edits can reuse the cached parsed gadgets. The snapshot tool still hashes external source
and target inputs and invalidates their reader modules when those inputs change.

## Validation and remaining work

**Passed at 2026-09-08 17:45:59 UTC:** 9,133 aggregate jobs, all 59 milestone exports accepted
with standard axioms only, and all 920 actual target inputs matched the checkout and private
snapshot. The broader manifest contains 2,188 inputs. Two checkout files changed outside the
actual target dependency closure: `Audit/Gidney2025/HoarePowerProductRelease.lean` and
`Examples/CompilerExport/RotationCertificate.lean`. Both are retained in the report; the
broader snapshot is not claimed fully unchanged. No target-input mismatch was waived.

The first aggregate passed its Lean checks, but freshness validation detected a concurrent
change to `Gidney2025.prog`: comments and another gadget's source specification were added.
The checked gadget body was unchanged. The snapshot was refreshed, affected readers rebuilt,
and the complete aggregate and freshness validation passed for the actual target inputs.
The initial build and discrepancy reports are preserved under
`ReusableCompilation.printed-measurement-source-drift.*` and
`PrintedMeasurement.source-drift.validation.json`.

Final results are in `PrintedMeasurement.validation.json` and
`ReusableCompilation.source-check.json`. The previous passing milestone remains under
`ReusableCompilation.before-printed-measurement.*` and
`RunGrouping.before-printed-measurement.validation.json`.

This milestone proves the real gadget's compilation, not its complete saved specification
row: `gQftStage` has no quantum contract in that row. The generic endpoints cover the quantum
approximation assertion column; they do not by themselves prove every outcome, resource,
SSA or verification-directive column. No saved `.prog` or `.qppm` was changed here.

Full Examples/Shor coverage remains open. In particular, measurement followed by retained
classical control/reset needs its own generated rule and invariant propagation. The existing
`RecordedReadout` theorem is available for that next step. Descending/embedding dispatch,
reverse/control prepass provenance, synthesis inside merged runs, automatic symbolic error
ceilings and complete saved-spec-column proofs also remain.

Reproduce with `snapshot_reusable.py <private-directory>`, then a private
`lake --no-cache --rehash build FormalRV.Audit.CompilationApproximation_2026_09_05.ReusableCompilation`,
then `snapshot_reusable.py --verify` and
`validate_checked_calls.py --milestone printed-measurement`.
