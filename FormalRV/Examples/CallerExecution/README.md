# CallerExecution: the caller works while a call is active

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The gadget `work` borrows data qubit 0, applies a 100 ns gate and prepares one private ancilla for 1,000 ns. It
releases the ancilla at 3,000 ns and returns at 4,000 ns. Until then its private ancilla is out of reach of the
caller. In the meantime the caller prepares an ancilla of its own, applies a gate to it, releases it, and
applies a gate to data qubit 1. After the return it applies a last gate to data qubit 0.

| Example | Peak | Final time |
| --- | --- | --- |
| [`active_private`](active_private.sysprog) | 4 qubits | 4,100 ns |
| [`historical_peak`](historical_peak.sysprog) | 7 qubits | 5,100 ns |

- `active_private`: two data qubits, one ancilla of the gadget and one of the caller give 4. The last gate
  starts at 4,000 ns and takes 100 ns.
- `historical_peak`: the caller first allocates five ancillas, which makes seven qubits with the data, and
  releases them at 1,000 ns. A gate on data qubit 0 ends at the same time, and then the call starts. The call
  itself uses two qubits; the peak of the program stays seven. The last gate ends at 1,000 + 4,000 + 100 ns.

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases in [`caller_execution.cases`](../../../ftq_vm/ocaml/test/cases/caller_execution.cases) validate both
files and test these changes:

| Change | Resource VM |
|---|---|
| The caller uses the private ancilla during the call, or after its release but before the return | `QUBIT_BUSY` |
| `active_private` on a machine with three qubits | `CAPACITY_NOT_ADMITTED` |
| The caller uses data qubit 0 after the gate of the call, but before the return | validated |

The Python VM refuses the last one (`CALL_OWNERSHIP`): it holds a borrowed qubit until the return, the resource
VM only from its first to its last use
([VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)). The
figures are upper bounds of the printed schedules.
