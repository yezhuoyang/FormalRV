# Source-linked family extent admission

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The R2 family call check previously verified names, codes and caller visibility but did
not compare declared family sizes.

The OCaml `Qec_call_arguments.validate_families` now substitutes every scalar actual
into the callee's family extent before comparing it with the caller's declaration.
It accepts only when natural subtraction `required - available` simplifies to zero.
This permits a smaller callee family to use the caller's prefix. It does not rely on
a witness, and unresolved inequalities produce a diagnostic naming the family and both
extents. Calls in guards, zero-trip loops and uncalled gadgets are checked structurally.

## Actual compiled examples

Both files come from the OCaml compiler, with explicit machine, gadget and program
specifications supplied before compilation. The source declares three FiveQubit blocks
and calls `touchSized(LogicData, 2)`. The gadget declares `FiveQubit[n] LogicData` and
updates logical Z on block `n - 1`. Thus the source binding selects block 1, whose
physical qubits are data[5:9]. The emitted system call retains the scalar argument 2.

| Output | Frame-update latency | Persistent qubits | Actual finish |
| --- | --- | --- | --- |
| extent80.sysprog | 80 ns | 3 × 5 = 15 | 80 ns |
| extent140.sysprog | 140 ns | 3 × 5 = 15 | 140 ns |

The independent VM reproduces both hand calculations. Its negative tests increase the
machine's frame latency beyond the scheduled gadget span, and change the call's scalar
to 4 so its physical operand exceeds the data register. Other service capacities
are explicit but unused by this frame-only workload; the existing service-focused VM suite
continues to test routing, decoding, factory and all bandwidth constraints.

The compiler tests additionally cover all 81 pairs of constant extents from 0 through 8,
symbolic and nested substitution, insufficient caller extents, unexecuted call sites, and
the distinction between a valid single witness and a universal bound. Testing a zero
family size here concerns the call boundary only; a body accessing block zero would still
need a separate local operand-bound proof.

## Replay and boundary

Validation on 2026-09-10: the full OCaml suite passed, including the new extent regression and the existing 100,000-call
structural walk. Both independent VM audits matched the hand calculations; all 259 VM tests
passed.

From `compiler`, in the configured OCaml environment:

```text
dune runtest --build-dir _build_system_contracts
dune exec --build-dir _build_system_contracts test/qec_family_extent.exe -- ../FormalRV/Examples/FamilyExtent
```

From the repository root:

```text
dune runtest --root ftq_vm/ocaml
python3 -m unittest discover -s ftq_vm -p "test_*.py"
```

The inequality simplifier is deliberately incomplete: some
valid symbolic inequalities require further proof infrastructure and are refused. Full
body addressing/ownership, arbitrary callee quantum composition, universal allocator SSA
preservation, and executable/parser refinement remain separate obligations. There is no
new paper resource conclusion or claim of optimal scheduling.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
