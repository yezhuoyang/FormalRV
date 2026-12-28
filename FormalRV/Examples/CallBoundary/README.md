# CallBoundary: what a gadget call hands back to its caller

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Two programs run two calls at the same time and then use the qubit that each call returns. Each file states its
machine, its factory and the budgets of the gadget and the program.

| Example | Two concurrent calls | Peak | Final time |
| --- | --- | --- | --- |
| [`ancilla_outputs`](ancilla_outputs.sysprog) | Each prepares and returns one ancilla | 4 qubits | 1,100 ns |
| [`magic_outputs`](magic_outputs.sysprog) | Each produces one magic state and releases its two workspace qubits | 8 qubits | 6,100 ns |

Both programs start with two data qubits.

- `ancilla_outputs`: each call adds one ancilla, prepared for 1,000 ns. The caller then applies two concurrent
  100 ns gates to the returned qubits and releases them. Peak: 2 + 2 = 4.
- `magic_outputs`: each call prepares its output for 1,000 ns, then holds one factory and two more workspace
  qubits for 5,000 ns. The workspace is released at 6,000 ns, and the two gates of the caller end at 6,100 ns.
  Peak: 2 + 2 × 3 = 8, although four qubits are live after the calls return and two at the end.

These are upper bounds of the printed schedules, not lower bounds.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases in [`call_boundary.cases`](../../../ftq_vm/ocaml/test/cases/call_boundary.cases) validate both files
at the values of the table. They also refuse four changes:

| Change | Refusal |
|---|---|
| The caller uses an output 1 ns before the call returns | `QUBIT_BUSY` |
| Both calls borrow the same data qubit | `QUBIT_BUSY` |
| The gadget does not release its workspace | `GADGET_RETURN_SPEC` |
| The machine of `magic_outputs` has seven qubits | `CAPACITY_NOT_ADMITTED` |
