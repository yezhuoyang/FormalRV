# D1 source coverage ledger

Audited against `compiler/lib/qppm_ast.ml` and `Rules1.lower_step`, not the old rule-table prose.
There are **17 OCaml constructors**. This ledger identifies the checks required for each;
it does not claim the remaining D2 local-protocol or D3 whole-resource composition gates.

All accepted plans go through `NativePlanCoverage.checkFile`. Its `source_children` and
`emission` theorems expose complete source children and the checked target form at every node.
The operand, record, allocation and port-bound passes strengthen that same plan; they do not
accept a substitute source tree. `export_plan` refuses unresolved producers and dropped work.

| Constructor | Actual lowering / permitted erasure | Additional resource-relevant check |
| --- | --- | --- |
| `Nop` | `Skip`; identical state | `NativePlanCoverage.emitted` |
| `App` | Ordered sequence; skip-only sequence wrappers may disappear | Exact child/state seams in `NativePlanCoverage.emitted` |
| `ForRange` | Retained ascending loop | `NativePlanReservations.loopCheck`, `pitch_bound`; `NativePlanRecords.loopCheck` |
| `ForRangeH` | Same retained trip range in QEC | Same pitch/placement/record gates; normalization retains its source constructor |
| `ForRangeDown` | Ascending counter and singleton descending source-index binder | Coverage checks both bounds and counter expression; reservation and record loop checks |
| `Ite` | Constant-selected child, or two complementary zero/one-trip branches | `sourceChildren` selects the correct constant arm; emission checks predicate and both dynamic arms |
| `Cond` | Full runtime guard; specialized measurement or conditional frame | `NativePlanRecords.readCheck` checks selector; operand and allocation gates check the guarded operation |
| `Embed` | Wrapper disappears; data placement is accumulated | `NativePlanOperands.placementCheck`; child control structure retained |
| `Call` | One retained call with source arguments and seven hidden ABI arguments | `NativePlanCalls.localCheck`, `hidden_values`, `checked_cursor`, `checked_widths`; record/port call checks |
| `MeasP` | Complete scoped measurement protocol | `NativePlanMeasurements.bodyCheck`, `body_certificate`; operand and record publication checks |
| `Meas` | Singleton Z measurement protocol | Same measurement, operand and publication checks |
| `PrepMagic` | Allocation plus T/CCZ delivery or explicit Y+ preparation | Coverage species/width; `preparation_width`, allocation and prepared-port transitions |
| `PpmRot` | Retained symbolic rotation with resource fields | `NativePlanMeasurements.rotationCheck`, `NativePlanOperands.operandsCheck`, allocation gate |
| `FrameP` | Retained frame | `NativePlanOperands.operandsCheck`; zero physical cost does not erase the instruction |
| `FrameC` | Named refusal: OCaml representation lacks the signed angle | Coverage rejects this constructor; no false zero-cost Pauli-frame replacement |
| `Gate` | Named refusal: gate-to-PPM lowering must run first | Coverage rejects it; magic demand cannot disappear through `Skip` |
| `Rot` | Named refusal: rotation-to-PPM lowering must run first | Coverage rejects it; symbolic rotation must use `PpmRot` |

## Original source to normalized source

`SourceNormalization` composes the existing checked formal renaming with
`SourceLoopNormalization`. Its intermediate source is constructed from original bodies and
actual formal names, not supplied as an unchecked replacement body.

The loop pass checks the entire control tree and every non-binder field. `nodes_cover` proves
that the checked node list covers the complete original tree. Loop bounds use the enclosing
aliases; only the body enters the new binding. `index_value` proves uniform numeric preservation
for arbitrary scalar values and arrays. `global_index` protects ambient register capacities.
The file check preserves code declarations, public dimensions, parameters and witnesses.

The exporter selects this gate only when loop binders change; formal-only and exact-source
exports retain their existing format. Both certificate modes share `NativeScopedArtifact.CheckedData`.
The public `CheckQecPlan.ps1` accepts both and keeps instance resource claims explicitly scoped.

## Acceptance evidence

`compiler/test/fixtures/translation/NormalizationShadowed.qppm` combines a global/formal/loop
collision with an occupied generated-looking name. `NormalizationNested.qppm` exercises ascending,
head-first and descending loops with shadowing and enclosing-scope bounds. Their generated
Lean files check actual source,
target, code, native plans and freshness; `Audit.lean` rejects altered bounds, a deleted call,
a changed call argument, global capture, altered capacity and changed loop direction.
These additional focused regressions
do not alter the fixed release manifest; their actual exports live in `Examples/SourceNormalization`.

Retained native regressions: `global_capacity`, `lowering_plan`, and `compact_plan`.
The original `GlobalCapacity.ScopedResources` is the backward-compatibility gate. D2 remains
responsible for the complete local-protocol inventory and D3 for composing resource guarantees
through the accepted control/call tree. This ledger does not add a sixth milestone.

Retained constructor coverage controls live in `CompilerExport/NativePlanCoverageControls`
(sequence children/seams, preparation delivery, rotation rounds), `NativePlanOperandControls`
(measurement factors, rotation axes, port order and scope), `ControlScope/Audit` (parameter
branches and capture), and `SourcePasses/Audit` (loop/gadget admission). The native
`lowering_plan` suite covers failed-subtree refusal, guarded preparation, descending loops and
retained calls. Dedicated native suites include `public_frames`, `embedded_scope` and
`source_passes` for the remaining frame, embedding and source-admission cases.
Every row uses the generic `source_children` and `emission` conclusions; the row-specific
checks above supply the stronger bindings. This is a structural/resource pass, not a theorem
of quantum semantic equivalence.

### D1 closure evidence (2026-09-19)

- The targeted normalization build and all seven clean-proof gates pass, including six
  mutation refusals. The formal-only `GlobalCapacity.ScopedResources` API remains compatible.
- Both actual compiler exports regenerate identically, including the QEC text. They are
  registered in `ReviewQecExamples.ps1` for regeneration and Lean checking.
- `CheckQecPlan.ps1 -Source compiler/test/fixtures/translation/NormalizationShadowed.qppm
  -CheckResources -Parameters @{n=3; qecLoop0=7}` succeeds, including source/output freshness,
  the normalized artifact certificate, four-space allocation and physical reservation.
  This is explicitly an instance result, not the D3 family theorem.
- Native `global_capacity`, `lowering_plan`, and `compact_plan` regressions pass.
- Retained coverage/operand, ControlScope, SourcePasses and formal-only resource controls build
  successfully (4,079 build jobs). Native `public_frames` passes 3,456 controls plus guarded
  relocation; `embedded_scope` and `source_passes` also pass.
- Manifest inventory remains 51 registered QEC sources and 27 ordinary system inputs.

Logs are in `compiler/_scratch/d1-audit-final.log`, `d1-public-shadowed.log`,
`d1-native-regressions.log` and `d1-retained-controls.log`. Scratch logs are local evidence;
the checked-in fixtures and workflow reproduce the checks.
