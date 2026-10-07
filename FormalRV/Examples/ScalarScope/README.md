# Scalar scope before QEC lowering

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

R2 now checks its incoming QEC AST before simplification, family-argument erasure or
loop elimination. Checking only the emitted system program can miss an invalid original
expression: `missing - missing` may simplify to zero, and a family extent can disappear
entirely from the system signature. The new check does not infer missing parameters.

[qec_scalar_scope.ml](../../../compiler/lib/qec_admission/qec_scalar_scope.ml) inspects all statement constructors, including logical
addresses, both band endpoints, extraction parents, merge-check workspace, split yields,
classical selectors, synthesis bands and table-bound indices. It checks scalar actuals
after positional family/scalar projection, but before simplifying the actual expressions.
It also checks declarations, totals, witness names, every unused gadget, guards and all
loop bodies. Loop bounds use the enclosing scope; the body receives a fresh binder; that
binder cannot escape into the following statement. A family identifier is not a scalar.

This pass checks scalar scope only. It does not establish table availability, numeric
operand bounds, family ownership, protocol readiness or historical allocation uniqueness.
Those remain separate obligations. In particular, accepting a lexically valid loop does
not itself prove that a varying family extent fits the caller on every iteration.

## Lean rules

`Compile.QecScalarScope.check_sound` and `check_complete` relate the executable check to
the inductive `Scoped` contract for all six QEC program constructors. Statement expression
collection covers every QEC statement constructor. `every_declared_body` exports scope
proofs for the complete program and every gadget, including uncalled ones.

`eval_congr` proves that an accepted expression's value depends only on its declared scalar
scope, for arbitrary valuations and a shared array environment. `statement_eval_congr`
applies it to every collected statement payload. No arbitrary fallback value can affect
an accepted scalar expression. The statement deliberately does not assert that an absent
array/table binding is acceptable; table availability needs its separate admission rule.

The existing extraction certificate command now emits `qec_scalar_scope` beside its
family, source, quantum, protocol, storage and resource proof gates. Existing theorem
statements and the canonical system-level scope checker remain unchanged.

`Controls.lean` contains a checked counterexample to relying on family-extent normalization:
the former extent check accepts a signature containing `missing - missing`, whereas the
new source-scope check rejects it. Other controls cover arbitrary loop bounds, shadowed and
escaped binders, unused gadgets, family names used as scalar actuals and table indices.

## Actual compiler artifacts

Both sources declare parameter `k`, with witness `k = 3`, and a FiveQubit family of `k`
blocks. The complete program calls `touchSized(LogicData, k)`. The callee binds scalar `n`
to that actual and updates logical Z on block `n - 1`. The emitted call retains `k`.

| File | Frame-update latency | Physical qubits at k = 3 | Actual finish |
| --- | --- | --- | --- |
| scope90.sysprog | 90 ns | 5 × 3 = 15 | 90 ns |
| scope170.sysprog | 170 ns | 5 × 3 = 15 | 170 ns |

Each file has explicit machine, gadget and program specifications, with units. The two
Lean modules check the original saved QEC text, full source and emitted calls, source
scope, family extents, and machine/specification agreement. The quantum proof uses the
existing direct-frame receipt and the source-binding function for the complete actual
argument list. The canonical resource certificate checks the full materialized program,
SSA, ownership and machine admission at the supplied witness.

The universal scalar-scope theorem is distinct from these resource/quantum certificates
at `k = 3`. The VM independently observes 5, 10 and 15 qubits for `k = 1, 2, 3`; it rejects
`k = 4` against the 15-qubit machine. It also rejects a missing call scalar and an increased
frame-update latency that no longer fits the schedule. The additional witness executions
are audit controls, not a universal Lean resource theorem.

`VM_AUDIT.json` records both saved executions, their witness, machine and hashes of the
source, machine, specification and system files. The remaining machine services are
explicit but inactive in this frame-only workload; the existing independent VM suite
tests their active capacities, bandwidths and latencies separately.

## Replay and remaining boundary

Validation on 2026-09-10: all 42 new explicit Lean proof gates passed using standard axioms
only. The final example build completed 3,803 jobs; the strengthened single/sequence
extraction command regressions passed in the 3,835-job combined build. The full OCaml
suite passed, both saved VM audits matched the hand calculations, and all 263 VM tests
passed. No `sorry`, custom axiom or `native_decide` was introduced.

From `compiler`, in the configured OCaml environment:

```text
dune runtest --build-dir _build_system_contracts
dune exec --build-dir _build_system_contracts test/qec_scalar_scope.exe -- ../FormalRV/Examples/ScalarScope
```

From the repository root:

```text
lake build FormalRV.Examples.ScalarScope.Controls
lake build FormalRV.Examples.CursorSSA.Extraction FormalRV.Examples.PaperExtraction.Signed.Automatic
python scripts/vm_audits/audit_qec_scalar_scope.py FormalRV/Examples/ScalarScope/VM_AUDIT.json
python -m unittest discover -s ftq_vm -p "test_*.py"
```

The compiler regression checks 19 malformed statement payloads, six hidden/escaped-scalar
cases, five malformed files, table indices, and a 100,000-call source without expanding
callee bodies. This is a structural-walk scalability test, not a benchmark of a complete
paper quantum/resource proof.

The production driver currently passes the QEC AST produced by R1 into R2; this change
does not add a standalone OCaml reader for arbitrary `.qec` text. Universal parser/executable
refinement, complete body addressing and protocol/quantum correctness for every lowering
branch, and universal allocator SSA preservation remain open. Source and target scope
checks are both necessary but do not by themselves prove their semantic equivalence.

## Check this example

The local [Controls.lean](Controls.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.ScalarScope.Controls
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
