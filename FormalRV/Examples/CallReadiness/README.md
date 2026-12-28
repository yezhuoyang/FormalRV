# CallReadiness: calling a gadget on qubits that are still in use

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A call may start only when its input qubits are ready. The five listings call a 1000 ns gadget `work`, which
applies a 100 ns gate to its data and prepares one private ancilla (1000 ns), released at return. The caller
then applies a last 100 ns gate.

| Case | Call starts (ns) | Peak (qubits) | Final time (ns) |
| --- | ---: | ---: | ---: |
| [`zero_entry`](zero_entry.sysprog) | 0 | 2 | 1100 |
| [`after_gate`](after_gate.sysprog) | 100 | 2 | 1200 |
| [`different_ready`](different_ready.sysprog) | 200 | 3 | 1300 |
| [`history_peak`](history_peak.sysprog) | 1100 | 4 | 2200 |
| [`two_calls`](two_calls.sysprog) | 100 | 4 | 1200 |

- `different_ready` passes two qubits that become ready at 100 and 200 ns, so the call waits for the later one.
- `history_peak` first allocates and releases three ancillas beside its data qubit. That earlier peak of four
  stays the peak of the program, and it is not charged to the budget of the call, which uses two qubits.
- `two_calls` passes two used data qubits to two concurrent calls, each with one private ancilla.

These are upper bounds of the printed schedules.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases in [`call_readiness.cases`](../../../ftq_vm/ocaml/test/cases/call_readiness.cases) validate the table
and move each nonzero start one nanosecond earlier, which the resource VM refuses (`QUBIT_BUSY`). Two more cases
concern what a call hides:

- A private ancilla that is released inside a call cannot be used by another call before the first one returns
  (`DOUBLE_ALLOCATION`).
- Two overlapping calls that borrow the same data qubit at disjoint gate times are validated (1,300 ns, 4
  qubits), as is the same schedule without calls. The resource VM holds a borrowed input from its first to its
  last use. The Python VM refuses the version with calls (`CALL_OWNERSHIP`); the difference is listed in
  [VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).
