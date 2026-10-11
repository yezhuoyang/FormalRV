# Source call completion

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The runtime budget must cover the source program's call returns, even if its last physical
instruction finished earlier or it has no physical instructions. These examples isolate that rule.
Every file declares a machine, factory assumptions, complete gadget service profiles, and a program
budget. All numbers are artificial test assumptions.

| File | Primitive completion (ns) | Source return horizon (ns) | Reason |
|---|---:|---:|---|
| empty_call | 0 | 1500 | Empty 1000 ns call starts at 500 ns |
| nested_empty | 0 | 3000 | Outer 2000 ns call starts at 1000 ns; child returns at 2500 ns |
| loop_empty | 0 | 4100 | Four calls, starts 100, 1100, 2100, 3100 ns |
| parameter_span | 0 | 1700 | Argument supplies a 1500 ns span; call starts at 200 ns |
| late_return | 600 | 1500 | A 100 ns gate finishes long before its call returns |

`SourceCompletion.Event` describes actual completion events in the source syntax. It includes
call returns, nested calls, and every executed loop trip. `SourceCompletion.check_sound` proves
that accepted source events all meet the enclosing deadline. The checker also requires each
callee's body, including nested empty calls, to finish within its declared span, and requires that
span to fit the gadget's named runtime budget. It reuses canonical operation instantiation and
the existing specification reader. Runtime guards remain unsupported and fail explicitly.

Both resource certificate commands now produce a kernel-checked `source_completion` companion
before constructing the primitive resource certificate. Use its `all_events_finish` theorem for
source return bounds. `certificate` still carries physical lifetime/protocol/machine admission;
it alone is not the new source-return theorem. `Proofs.lean` proves concrete return events, so the
upper bounds cannot pass merely because there are no primitive operations.
`ProgramCompletion.upper_bounds` and `scheduled_upper_bounds` join both components into a single
qubit/source-return theorem, tying them to the same file, machine-derived timing, specification
fields, and budget. `late_return.program_bounds` demonstrates this final combination. Machine
service and protocol guarantees continue to come from the existing physical certificate.

`ParametricCalls.lean` proves a single source AST with a variable loop bound for every natural
witness `n`. It proves canonical source expansion and an upper return bound of `100 + 1000*n` ns.
For every positive iteration count it constructs the final call-return event at that time. Thus
the symbolic theorem retains observable call boundaries even though its primitive trace is empty.

The independent VM originally accepted an empty child returning after its parent. The regression
test demonstrated that failure, and the VM now checks every child call interval directly. Lean
also proves this mutation is refused, as well as too-small program and callee runtime budgets.

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/call_completion.cases` run the five files. The resource VM
validates each at its source-return horizon (1,500, 3,000, 4,100, 1,700 and 1,500 ns), and refuses
an empty child that returns after its parent (`CALL_SPAN`) and too-small program and callee
runtime budgets (`PROGRAM_BUDGET`, `GADGET_BUDGET`).

These are bounds on the **concrete source schedule**, not lower bounds over alternative schedules.
The source checker does not optimize scheduling or prove quantum semantics, noise correction,
compositional qubit ownership, or idle-maintenance correctness.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallCompletion.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
