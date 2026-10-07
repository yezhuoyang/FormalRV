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

Run `python -m unittest ftq_vm.test_ssa_integrity -v` from the repository root.
The three negative fixtures intentionally cannot obtain resource certificates.

## Lean obligations

[ProtocolSSA.lean](../../QParamSpecSys/SSA/ProtocolSSA.lean) derives an exact append-only record history and
unique writes from the existing canonical protocol checker. Its
`materialized_ssa` theorem links that history to the existing complete source
expansion relation, including calls and loops. It requires successful source
materialization and the full canonical resource certificate; neither is assumed
to follow automatically from OCaml compilation.

[TraversalIntegrity.lean](../../QParamSpecSys/SSA/TraversalIntegrity.lean) proves primitive-loop expansion length for
arbitrary natural trip counts. Its `2^63` regression theorem does not enumerate
the loop or prove that executable materialization can handle that size: it proves
that a successful materialization cannot return only the preceding operation.

`Proofs.lean` builds a resource certificate from `distinct.sysprog`, proves the hand
observation, and applies the universal SSA theorem to that actual certificate.
The existing canonical certificate continues to enforce machine services,
lifetimes, routing, record readiness, factory demand, and authored budgets.

## Paper readiness

The current paper targets do not yet support physical-resource conclusions:
all three existing `.sysprog` files under `Audit` fail independent parsing with
`MISSING_SPEC`. Current production compiler diagnostics refuse Gidney2025 on a
latest-record alias and GE2021 on a loop binder `g` shadowing a global scalar.
The CainXu2026 run was interrupted after substantial runtime and memory use,
without a compilation result. The runs used the explicit Shor example machine
solely to exercise the compiler, not to assert paper hardware assumptions.

`compiler/_scratch/resource-review/PAPER_SYSTEM_READINESS.json` records source and
target hashes, exact refusals, and the diagnostic machine hash. Complete paper
proofs require current admitted artifacts, faithful QEC/quantum refinement, and
resolved paper parameters/tables and architecture assumptions. The existing
program-level gate-count proofs are not physical time/qubit proofs.

The reproducible combined checkpoint is
`compiler/_scratch/resource-review/SSA_INTEGRITY_AUDIT.json`. Its `goal_complete`
field intentionally remains false: passing these checks does not close universal
QEC compiler correctness or the three complete paper proofs.

The settled checkpoint passed 48 VM examples, 164 Python tests, and 17 fresh
Lean cleanliness checks, reproduced all 12 compiler maintenance artifacts, and
detected no source drift. The full OCaml `dune runtest` suite also passed in the
isolated `_build_ssa_integrity` build directory. The first combined audit was
correctly rejected for fixture edits during its run; the settled rerun above is
the report to use.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CompilerSSAIntegrity.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
