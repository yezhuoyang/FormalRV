# Recursive QROM resource equations, 2026-09-09

**Subsequent checkpoint:** [QromSummary.md](QromSummary.md) closes the fixed-fuel operation-row
gap for the live GE2021 file. The guarded-equation artifact described below is now preserved
as `GE2021GuardedResources.qppm`; its earlier theorem statements remain intact, and the new
live-file proof checks preservation of instructions/specifications and the closed summaries.

The saved GE2021 `unaryQROMSegCoh` operation functions omitted the gadget's base-case
guard. Even at depth zero they called themselves until specification-evaluator fuel ran
out. `ResourceExpressions.derive` deliberately sums both parameter branches for static
reservation; using that rule for a self-recursive equation was the defect.

`RecursiveResourceExpressions` adds a separate derivation that retains guards enclosing
calls into cycles in the gadget call graph. Other branches and all measured conditionals
retain the existing conservative reservation. A theorem proves that acyclic derivation
agrees with the old emitter. The guard translation covers zero, nonzero, and bit tests and
preserves arbitrary expression values, including nonzero approximation budgets.

`scripts/EmitQppmExamples.lean` now uses that derivation. Only the three recursive GE2021
operation definitions have been repaired in the saved corpus. Their generated expressions
are in `QromResourceEquations.txt`; `QromResourceGuardRepair.json` records the original and
replacement lines and whole-file hashes. Reversing precisely those replacements recovers
the original hash. The source program, target instructions, and source semantic clauses
have not been regenerated.

For every natural depth `d` and word width `W`, the proved closed forms are:

| Resource | Conservative count |
| --- | --- |
| Measurements | `6*W*2^d + 79*(2^d-1)` |
| Frame updates | `8*W*2^d + 82*(2^d-1)` |
| T states | `7*(2^d-1)` |
| Synthesis error | `0` |

`EkeraRecursiveResources` pins the expressions to derivation from the actual parsed gadget
and to its first-match saved definitions. It proves the values at **every fuel at least
`d+1`**, not at a chosen finite parameter instance. The source/QROM primitive fragment has
no pending synthesis. No positive-error program is assigned zero error by this result.

`RetainedResourceExecution` projects actual PPM instructions and retained calls to resource
counts. Calls use the actual first matching gadget and natural argument bindings. Missing
calls, unresolved synthesis, and unsupported magic species have no execution rule. Its
resolved-fragment bound reuses `ResourceUsage.execution_le_reserved`. Generic sequence,
branch, conditional, loop, and call rules compose resource budgets. `RetainedResourceBudgets`
discharges non-call syntax once, leaving clients only the actual callee obligations.

`EkeraRecursiveExecution` connects the closed forms to this retained-call resource
projection by induction on depth, with an independent finite-execution witness. Its endpoint
uses the operation/error fields of the actual saved QROM row. These proofs do not provide
the still-missing recursive quantum/SSA scoper or the full nine-field physical reservation.

## Validation status

Focused Lean checks have accepted all five new modules, including the endpoint connecting
the actual saved row with the retained-call resource bound and finite-execution witness.
The emitter compile check also passed. Nine Python tests pass, covering namespace/source
snapshots and UTF-8-preserving repair (`RecursiveQrom.tests.log`).

**Validated at 13:40:44 UTC on 2026-09-09:** the coherent aggregate passed all 9,196 jobs.
All 33 guarded exports across the five new modules were accepted with standard axioms only.
All 989 actual target inputs and the broader 2,420-input freshness inventory match both the
checkout and private build. There are no missing/rejected exports, unrecorded target inputs,
unresolved literal paths, or input mismatches. See `RecursiveQrom.validation.json`,
`RecursiveQrom.freshness.log`, and `ReusableCompilation.build.log`.

The first aggregate attempt reached its final import module and exited with code
`1073807364`, without a theorem diagnostic. Its log is preserved in
`RecursiveQrom.aggregate-failed.log`; the subsequent successful retry required no proof
changes or validator relaxation.

## Reproducing the checks

Use `snapshot_reusable.py <private-Lake-project>` from this audit directory to snapshot the
proof closure and stamp readers of external `.prog`/`.qppm` files. In the private project,
build `FormalRV.Audit.CompilationApproximation_2026_09_05.ReusableCompilation`, saving its
output to this directory's `ReusableCompilation.build.log`. Then run these commands from
this audit directory:

```text
python snapshot_reusable.py --verify
python validate_checked_calls.py --milestone recursive-qrom
python -m unittest test_qrom_resource_repair.py test_checked_exports.py test_snapshot_reusable.py
```

The validator requires a successful aggregate footer, every new axiom guard, and fresh
actual target inputs. Its job/export totals count build tasks and declarations, not fully
proved whole programs. `GenerateRecursiveResourceEquations.lean` generates the three
operation equations from the parsed saved gadget; `repair_qrom_resource_guards.py` applies
only those definitions and records their original and replacement bytes.

## Remaining boundaries

The current specification-function evaluator returns zero at exhausted fuel. The `d+1`
condition is therefore essential: these theorems do not establish the recursive row for
arbitrary depth under a fixed fuel of 64. A fuel admission proof or a proved closed-form
summary is still required at a fixed-fuel interface. Fuel is a specification-evaluator
condition, not a quantum VM resource.

Whole-program Examples/Shor quantum semantics, recursive scoped allocation, complete
capacity/access/SSA assembly, and the remaining saved resource rows remain open. The
measured-conditional definite-assignment restriction is retained: an outcome written only
on a skipped path cannot justify a later read. The previous validated aggregate is preserved
under `ReusableCompilation.before-recursive-qrom.*` and
`RecursiveResourceBranches.before-recursive-qrom.validation.json`.

Cain/Xu and Lookup have related recursive QROM gadgets, but their actual parameters, index
expressions, and fresh-record numbering differ. This GE2021 client does not certify or
repair those saved rows. The next reusable step is a certified closed-form resource summary
that avoids parameter-dependent specification fuel, followed by actual-file bindings for
the other recursive gadgets. The quantum/SSA scoper needs its own recursive composition proof.
