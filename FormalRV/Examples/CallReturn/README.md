# CallReturn: one of two active calls returns

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Two calls overlap, and one returns while the other is active. The machine has four qubits. Two data qubits stay
allocated; each call borrows one of them and reserves one private ancilla for its whole span.

| Example | Call 0 (ns) | Call 1 (ns) | First return |
| --- | --- | --- | --- |
| [`first_return`](first_return.sysprog) | [0, 2000) | [1000, 3000) | Call 0 |
| [`last_return`](last_return.sysprog) | [0, 3000) | [1000, 2000) | Call 1 |

Each call uses its ancilla for its first 1000 ns, so the two ancillas are never live together: three physical
qubits are in use at most. A caller has to count the reservations, and they reach 2 + 2 = 4.

At 2000 ns the first call returns. The reservation falls from four to three, and the caller applies a gate to
the returned data qubit at once. The data qubit of the other call stays reserved, even though its gate has ended
(at 1100 ns in `first_return`). That call returns at 3000 ns, and the last gate of the caller ends at **3100
ns**.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases in [`call_return.cases`](../../../ftq_vm/ocaml/test/cases/call_return.cases) validate both files at
3,100 ns with a bound of 4 qubits. They refuse a caller that uses the data qubit of the active call at 2000 ns
(`CAPACITY_NOT_ADMITTED`). Time and qubits are upper bounds of these schedules, not minima.
