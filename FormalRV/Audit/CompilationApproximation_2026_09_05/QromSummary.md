# QROM resource summaries at fixed fuel, 2026-09-09

Later checkpoint: [RecursiveQromRows.md](RecursiveQromRows.md) applies a shared local
certificate to the two Lookup files and Cain/Xu QROM, including seven saved operation rows.
The GE2021-specific validation and remaining-work description below record this earlier stage.

The live GE2021 `unaryQROMSegCoh` operation definitions now contain closed forms:

| Field | Value |
| --- | --- |
| Measurements | `6*W*2^d + 79*(2^d-1)` |
| Frame updates | `8*W*2^d + 82*(2^d-1)` |
| T states | `7*(2^d-1)` |
| Pending synthesis error | `0` |

`EkeraResourceSummary.saved_functions_stable` proves the actual saved functions at every
fuel at least **one**, for arbitrary natural `d` and `W`. `cost_at_default` specializes this
to the existing fuel of 64. `saved_operations_correct` bounds every retained-call resource
execution by the cost evaluated from that actual saved row and also reuses the finite
resource-execution witness. There is no depth cap and no quantum VM resource called fuel.

## Reuse and the preserved intermediate

`BinaryResourceSummary` provides a general expression for leaf and internal-node
contributions. Its evaluation proof works at any expression fuel and in arbitrary definition
environments. Only the depth/width reads need natural values; unrelated context entries may
be complex or real. The scalar theorem handles arbitrary complex values, including nonzero
approximation budgets, and the real-budget theorem establishes nonnegativity. These scalar
results do not supply a missing recursive quantum-error composition certificate.

`EkeraQromSummaryData` instantiates that general formula and connects it to the already proved
guarded QROM recurrence. The former `.qppm` is preserved byte-for-byte as
`GE2021GuardedResources.qppm`, with SHA256
`668797451cd20b52b20f8b7b77c79ff2d370c16ae7bdba120dff17528d276762`.
The old `EkeraRecursiveResources` reader now reads that explicit intermediate. All earlier
theorem statements and their sufficient-fuel premises remain intact.

The live-file checker proves that the full gadget table, program, parameters, all written
specification blocks, selected parsed specification, verification checks, outcome-error
expression, and complete resource row agree with the intermediate. It also checks the three
new first-match function definitions and equality of every other parsed function definition.
Thus an old artifact is used only through explicit preservation proofs to the actual file.
No old insufficient-fuel value is equated with the corrected count.

`call_stable` exports the summary for callers with arbitrary natural argument expressions.
It reuses the existing translation, arity, argument binding, and function-composition proof.
The caller does not need to reprove the QROM recurrence or expand its recursive tree.

## Generation and checking

This is currently a certified GE2021 summary postpass. The general example emitter still
produces guarded recursive equations; automatic summary discovery for arbitrary gadgets
and application to the Cain/Xu and Lookup files remain separate work.

From a coherent Lake project, run:

```text
lake env lean --run FormalRV/Audit/CompilationApproximation_2026_09_05/GenerateQromResourceSummary.lean
```

The helper reuses the proved summary and existing printer to write `QromResourceSummary.txt`.
From this audit directory, `python apply_qrom_resource_summary.py` applies only the three
definitions to the preserved intermediate. It refuses an unrelated change in the live file,
changed parameter lists, duplicate definitions, and overwriting prior provenance. Reapplying
the same summary makes no change. `QromResourceSummaryRepair.json` records the byte edits and
before/after hashes. The byte helper is not a correctness oracle: the Lean checker reads and
proves the actual resulting file.

The earlier guarded-equation generator and repair helper now target the preserved
intermediate, so they do not silently undo the live file's summary.

## Validation

**Validated at 14:03:20 UTC:** the aggregate passed all 9,199 jobs. All 19 guarded exports
across three new modules were accepted with standard axioms only. All 993 actual target
inputs match the checkout and private build. There are no missing/rejected exports,
unrecorded target inputs, unresolved literal paths, or private/target mismatches.

The initial focused build passed all 4,024 jobs. Thirteen Python tests pass, including UTF-8,
mixed line endings, unchanged comments, duplicate rejection, parameter-order rejection,
and recursive-summary rejection. Regeneration from the coherent build exactly matched the
applied summary, and both the guarded-intermediate helper and summary helper were verified
to make no changes when reapplied.

The broader 2,425-input freshness inventory records two concurrent checkout changes outside
the proof target: `FormalRV.lean` and `FormalRV/Compile/SymbolicRecordLookup.lean`. The broader
freshness command therefore reports a mismatch; the target validator passes under its
existing rules. See `QromSummary.validation.json`, `QromSummary.freshness.log`,
`QromSummary.tests.log`, and `ReusableCompilation.build.log`.

## Remaining scope

This closes the depth-dependent specification-fuel gap for this gadget's measurement,
frame, and T counts. It does not prove recursive quantum semantics, full access/SSA/capacity
admission, all nine physical resource fields, the remaining saved rows, or whole-program
Examples/Shor specifications. The intermediate's recursive row still requires `d+1` fuel;
the corrected live row requires only one. The measured-conditional read restriction remains
unchanged because the instructions are preserved.

The previous validated checkpoint is retained under
`ReusableCompilation.before-qrom-summary.*` and `RecursiveQrom.before-summary.validation.json`.
