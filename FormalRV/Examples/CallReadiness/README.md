# Calling gadgets with real input history

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These files contain explicit machine, factory, gadget, and program specifications. Their
figures are hand-calculated from 100 ns gates and 1000 ns ancilla preparation. Every callee
releases its private ancilla at return. The caller performs a final 100 ns gate after return.

| Case | Entry (ns) | Physical/reserved peak (qubits) | Final time (ns) |
| --- | ---: | ---: | ---: |
| zero_entry | 0 | 2 | 1100 |
| after_gate | 100 | 2 | 1200 |
| different_ready | 200 | 3 | 1300 |
| history_peak | 1100 | 4 | 2200 |
| two_calls | 100 | 4 | 1200 |

`different_ready` passes two qubits that became ready at 100 and 200 ns. `history_peak` first
allocates and releases three ancillas while retaining one data qubit: its earlier peak is four,
although the later callee uses only two. The call must preserve the historical maximum; it must
not charge the earlier allocation against its own two-qubit local budget. `two_calls` passes two
previously used data qubits into disjoint concurrent calls; each reserves one private ancilla.
These are concrete resource upper bounds, not new universal optimality claims.

The cases of `ftq_vm/ocaml/test/cases/call_readiness.cases` move each nonzero
entry one nanosecond earlier, and the resource VM refuses each (`QUBIT_BUSY`). The historical-peak
case compares the global peak of four to the callee's peak of two.

Run from the repository root:

```text
dune runtest --root ftq_vm/ocaml
```

The controls also check encapsulation. Internal release does not permit early reuse of a private
identity: the resource VM refuses it (`DOUBLE_ALLOCATION`). Shared inputs between overlapping
gadgets whose physical gate times are disjoint are refused by the Python VM (`CALL_OWNERSHIP`);
the resource VM validates that listing (1,300 ns, 4 qubits) and counts nothing for it in
`protocol_findings`: it holds a borrowed input per piece, from first to last use, one of the rules
listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. A corresponding flattened
primitive schedule is admitted with four qubits and 1300 ns.


## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
