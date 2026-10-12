# Loop declarations from certified interval bounds

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The compiler previously substituted the last loop value when computing a register declaration.
That understates decreasing indices, changing denominators, interior remainder peaks and table
lookups. It also counted unreachable literal-empty bodies. Seven regression controls failed before
the change. `Sys_ast.totals_env` now summarizes a lexical body, bounds each register ceiling with
the existing `Gexpr.bound_over` interval walk, then joins the enclosing declaration. It does not
unroll the loop. Temporary renaming preserves endpoint references to outer variables with the same
name. Unsupported bounds raise an explicit compilation refusal.

[DeclarationCeiling.lean](../../Compile/Lowering/Loops/DeclarationCeiling.lean) reuses `SymbolicBoundWalk.sound` and the existing substitution
representation. It proves that successful ceiling generation bounds every reached iteration,
including shadowed endpoint names. A local body bound composes into the enclosing declaration
without reopening the body proof. This is a local inference theorem, not a proof of the whole
OCaml `totals_env` traversal or its call-summary handling.

`Bounds.lean` contains actual OCaml inputs and inferred outputs for five symbolic families.

The four SysProg files come from the production declaration and scheduler passes on physical loop
ASTs. They are pass-level tests, not full QEC lowering examples. Each starts with four H instructions:
decreasing indices `10-i`, or repeated indices `i % 3`, for `i=0,1,2,3`.

| Profile | Gate latency | Gate slots | Decreasing declaration/peak | Remainder declaration/peak | Completion |
|---|---:|---:|---:|---:|---:|
| fast | 100 ns | 2 | 11 qubits | 3 qubits | 200 ns |
| slow | 250 ns | 1 | 11 qubits | 3 qubits | 1000 ns |

All declared data qubits are initially present; these peaks are not inferred from the number of
distinct gate operands. On the fast machine the scheduler produces two parallel layers. The
repeated data[0] uses remain ordered. The old decreasing declaration was 8 and the old remainder
declaration was 1; the independent VM rejects both.

The compiler tests also check 3960 actual iteration points across all four register namespaces,
fresh-name collisions, explicit unsupported-bound refusal, and a 100-million-trip declaration
without expansion. The resource VM refuses missing capacity, too-small program budgets, and concurrent
operations on the same qubit (`ftq_vm/ocaml/test/cases/declaration_loops.cases`).

Remaining scope: interval analysis can conservatively overdeclare. Symbolically empty loops can
still yield nonzero ceilings and require table witnesses. Unsupported exponent combinations are
refused, not guessed. Guarded-service accounting is separate and unchanged.

Reproduce with the OCaml switch active:

```powershell
Push-Location compiler
dune exec test/declaration_loops.exe -- --export ../FormalRV/Examples/DeclarationLoops ../FormalRV/Examples/PhysicalRanges/fast.sysprog
Pop-Location
dune runtest --root ftq_vm/ocaml
```

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
