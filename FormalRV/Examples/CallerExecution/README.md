# Caller execution during an opaque gadget call

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These examples read their actual `.sysprog` files into the canonical resource certificates and
compare the results with independent execution by `ftq_vm`. Both include explicit machine units,
a factory specification, a complete gadget resource profile, and a program specification.

| Example | Physical and reserved peak | Final time |
| --- | --- | --- |
| `active_private` | 4 qubits | 4,100 ns |
| `historical_peak` | 7 qubits | 5,100 ns |

The gadget borrows data qubit 0, applies a 100 ns gate, and prepares one private ancilla for 1,000 ns.
It releases the ancilla at local time 3,000 ns and returns at local time 4,000 ns. Its whole borrowed
and private footprint remains inaccessible to the caller until return.

While the gadget is active, the caller prepares a different ancilla, applies a gate to it, releases
it, and applies a gate to data qubit 1. The peak is two data qubits plus one gadget ancilla and one
caller ancilla. After return, a final caller gate on data qubit 0 finishes at 4,100 ns.

The historical case first allocates five ancillas, reaching seven physical qubits, and releases
them before entry at 1,000 ns. A prior data-qubit gate finishes exactly at entry. The callee must
therefore receive the actual nonzero readiness time. Its local peak remains two, while the global
historical peak remains seven throughout the later allocation and release sequence.

The proofs use `CallEntryExecution.enter_prefixes` to construct entry and every possible callee
prefix from the callee's existing certificate. It derives local space sanity from the exact entry
view, rather than assuming an arbitrary local snapshot has a sufficient peak.

`CallCallerSnapshot.run_preserves` constructs the whole four-instruction caller segment with no
intermediate physical snapshot witnesses. It retains the active gadget's actual borrowed view and
private leases. The example then composes a canonical internal release, gadget return, and final
caller instruction. `composed_physical_execution` relates that construction to the complete sorted
source instruction trace and proves its qubit bound. The incoming physical prefix/snapshot is
checked concretely; arbitrary recursive source layouts still need a general combined trace theorem.

`Constructed.lean` now removes that concretely supplied physical prefix/snapshot for `active_private`.
It applies `CallMixedExecution.Plan.from_initial`, constructing the entire physical run from initial
data ownership, the callee contract, and canonical opaque admission. The four-qubit bound and final
return of all temporary ownership are conclusions of the general induction. The ordering plan is
assembled explicitly; automatic source-plan assembly and general protocol composition remain open.

The separate source/resource certificate checks the printed upper schedule and all supported
machine constraints. These new cases do not add universal lower-bound or scheduler-optimality claims.

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of `ftq_vm/ocaml/test/cases/caller_execution.cases` run both files: the resource VM
validates them at 4,100 ns with 4 qubits and 5,100 ns with 7 qubits. It refuses use of a private
ancilla during a call and private identity reuse after internal release but before return
(`QUBIT_BUSY`), and a three-qubit machine for the four-qubit example (`CAPACITY_NOT_ADMITTED`).
Use of a borrowed data qubit after its gate has finished and before the call returns is refused by
the Python VM (`CALL_OWNERSHIP`); the resource VM validates that listing and counts nothing for it
in `protocol_findings`: it holds a borrowed input from first to last use, one of the rules listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

This extension closes entry space/readiness exposure and
caller-segment propagation; arbitrary recursive source/protocol composition and positive idle
maintenance remain open.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallerExecution.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
