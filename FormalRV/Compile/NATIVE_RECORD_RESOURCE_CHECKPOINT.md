# Native record-selection checkpoint — 2026-09-17

Resource deliverables: R2 (adaptive control and source operands) and R3 (record accounting).

`NativePlanRecords` checks the actual `Rules1.lower_measp`, `bind_slot`, `of_csite`, guarded
write, call-return and supported loop-export equations against exported native plans. It
extends `NativePlanOperands`, retaining all preceding resource/operand/header checks.

## Checked behavior

- A measurement publishes its source register and index, current loop depth, and the final
  two entries of the actual emitted outcome band. It still reserves all `2 * code.d`
  outcome records. The two quantities must not be confused.
- A guard or conditional frame resolves its source slot against the newest admissible
  exported writer at **entry**, and uses exactly that record band, namespace and depth.
  Different source registers (`c` and `m`) are distinct even at the same index. Potentially
  aliasing newer writes, uncertain writes, and opaque summaries block selection.
- Nonwriting leaves preserve exports. Guarded writes become optional; parameter choices
  block their outputs outside the choice. Sequence and wrapper transitions are checked.
- Ordinary call summaries match the callee root; source indices and output bands are
  substituted and rebased into the caller. Recursive summaries must conservatively cover
  the registers represented by the checked body. This does not prove recursive admission.
- Loop entry barriers, record pitches, export rebasing, and literal nonempty final-iteration
  summaries are checked. Other loop exports remain blocked from selection by this gate.

The generic `lookup_sound` theorem proves agreement with evaluated lookup for every parameter
environment; `selector_values` preserves the register, depth and both evaluated endpoints.
`every_node` extracts the reader and writer checks for every node of an accepted plan.
These prove finite context equations. A global execution-history induction is not claimed.

The exporter now emits `records_checked` and `source_records_checked`; the existing operand,
source, header, call, measurement, reservation and coverage theorem interfaces are retained
as projections. Exact original/normalized source-AST linkage remains mandatory. Parser,
serializer and raw-text/tree association remain the stated trusted boundaries.

## Concrete Example and evidence

`RecordSelection.qppm` uses a surface code with three rounds, imports a measurement result
from a gadget, mixes `c[0]` and `m[0]`, overwrites `c[0]`, and measures it again inside a guard.
Its actual emitted `.qec` distinguishes:

| Source read | Emitted selector |
| --- | --- |
| Initial `c[0]` | `c[4,6)` |
| Gadget-returned `m[0]` | `c[10,12)` |
| Guard before its body | `c[16,18)` |
| Inner frame after the body measurement | `c[22,24)` |

- `compiler/_scratch/native-records-fresh.log`: all 15 freshly exported Examples pass the
  combined record gate, including the two corpus loop examples and recursive fixtures.
- `compiler/_scratch/native-records-build.log`: generic proofs pass the clean-axiom checks.
- `compiler/_scratch/native-records-native.log`: focused native plan regression passes,
  now including RecordSelection and its 15 finite plan nodes.
- `NativePlanRecordControls` changes selector endpoints, depth, register, producer identity,
  producer band and guard timing while retaining the earlier local checks. Separate controls
  cover optional writers, distinct source registers and refusal of escaped loop summaries.
- `compiler/_scratch/native-records-final.log`: all ten mutations are rejected while their
  earlier local checks pass; all seven control suites and three regenerated saved certificates
  build successfully (4072 jobs including cached dependencies; exit 0). The generic and
  concrete theorems pass clean-axiom checks with no `sorry` or custom axioms.

The review script now regenerates and compares all three saved native-plan fixtures. Review
found that its `-Regenerate` branch previously omitted ReservationLoop even though the
freshness check required it; that omission is fixed. The new test and fixture are included in
the normal review/build entry points.

No incorrect OCaml quantum-lowering output was discovered in this batch. The additions expose
validation holes with corrupted actual output and fix the concrete regeneration omission.

## Remaining limits

Escaped loop-record inversion, symbolic nonempty final-iteration selection, nested final-value
summaries and call-export binder capture are conservatively refused by this new gate when it
cannot check them. Existing specialized proofs remain available; this checkpoint does not
claim their native integration. Global record histories, scoped/addressed allocation and
family-capacity bounds, and recursive source admission/local-probe adequacy remain open.
No new QPPM semantic or fault-tolerance proof is required by this checkpoint.
