# Complete SSA traversal checkpoint

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The compiler's optimized SSA evaluator previously wrapped an overflowing `2^63`
loop bound to zero, accepted the single write before that loop, and reported
`CLASSICAL SSA OK`. A recursive call after a valid prefix could produce the same
false success when the call-depth limit was exhausted. Both cases are reproduced
by `compiler/test/ssa_integrity.ml`; the repaired walks report `INCONCLUSIVE`
with `WALK ABORTED`, never success. Unknown callees, wrong arities, missing request
sizes, negative values, and overflowing address calculations also refuse. System
callee environments now use actual arguments plus global witnesses, preventing a
caller-local variable from silently replacing a callee's global loop bound.

These remain diagnostic checks at supplied parameter values, not a universal
correctness proof of the OCaml implementation. In particular, existing special
handling of unresolved guard loops and other structural checks still need their
own soundness arguments. Conservative arithmetic refusal can reject an expression
whose result would fit under a different evaluation order.

## Independent executable controls

All four text files declare an explicit machine, factory contract, and program
budget. They are test architectures, not estimates attributed to a paper.

| File | Hand expectation | VM result |
| --- | --- | --- |
| `distinct.sysprog` | One persistent qubit; two 1000 ns measurements; one 1500 ns decode | 1 qubit, 3500 ns |
| `duplicate.sysprog` | Second write reuses `c[0]` | `RECORD_OVERWRITE` |
| `overflow.sysprog` | A `2^63`-trip loop cannot be omitted | `EXECUTION_LIMIT` with max-ops 100 |
| `recursive.sysprog` | A retained prefix does not justify ignoring recursion | `RECURSION` |

Run `python3 -m unittest ftq_vm.test_ssa_integrity -v` from the repository root.
The three negative fixtures intentionally cannot obtain resource certificates.

## Lean obligations

[ProtocolSSA.lean](../../QParamSpecSys/SSA/ProtocolSSA.lean) derives an exact append-only record history and
unique writes from the existing canonical protocol checker. Its
`materialized_ssa` theorem links that history to the existing complete source
expansion relation, including calls and loops. It requires successful source
materialization and the full canonical resource certificate; neither is assumed
to follow automatically from OCaml compilation.

## Paper readiness

The current paper targets do not yet support physical-resource conclusions:
all three existing `.sysprog` files under `Audit` fail independent parsing with
`MISSING_SPEC`. Current production compiler diagnostics refuse Gidney2025 on a
latest-record alias and GE2021 on a loop binder `g` shadowing a global scalar.
The CainXu2026 run was interrupted after substantial runtime and memory use,
without a compilation result. The runs used the explicit Shor example machine
solely to exercise the compiler, not to assert paper hardware assumptions.

Complete paper
proofs require current admitted artifacts, faithful QEC/quantum refinement, and
resolved paper parameters/tables and architecture assumptions. The existing
program-level gate-count proofs are not physical time/qubit proofs.

## Check this example

No Lean module checks the files of this folder.

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
