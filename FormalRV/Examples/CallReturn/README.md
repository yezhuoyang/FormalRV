# Returning one of two active gadgets

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Each file contains its own explicit machine, factory, gadget, and program specifications.
The machine has four qubits. Two data qubits remain allocated throughout; each call reserves
one private qubit for its entire span. The concrete private allocations only touch at 1000 ns,
so the physical peak is three, while the full-call reservation peak is four.

| Example | Call 0 interval (ns) | Call 1 interval (ns) | First return |
| --- | --- | --- | --- |
| first_return | [0, 2000) | [1000, 3000) | Call 0 |
| last_return | [0, 3000) | [1000, 2000) | Call 1 |

At 2000 ns one call returns: reserved demand falls from four to three, the historical peak
stays four, and the other frame remains active. The caller can use the returned data qubit
immediately. Using the other call's data qubit at this time is forbidden even though its last
physical gate finished at 1100 ns. At 3000 ns that call returns; the final caller gate ends at
3100 ns. These figures are calculated from the text, independently of either checker.

`Proofs.lean` reads these exact files and applies the generic `CallMemoryReturn.ReadySnapshot.leave`
rule to both positions in the active-frame list. It constructs the actual physical prefix,
checks local completed contracts, transfers source capacity, and proves readiness from the
conservative caller ledger. Negative controls reject early use and duplicate return.
The cases of `ftq_vm/ocaml/test/cases/call_return.cases` run both files and mutate caller use to
test encapsulation: the resource VM validates both at 3,100 ns with a bound of 4 qubits, and
refuses the use of the other call's data (`CAPACITY_NOT_ADMITTED`). The VM result is not a premise
of any Lean theorem.

Run from the repository root:

```text
dune runtest --root ftq_vm/ocaml
```

These are concrete upper-bound and return-refinement tests. They do not assert that 3100 ns
is a universal time lower bound, or that four physical qubits are necessary for every schedule.
The general dynamic entry/internal-step/nested/protocol simulation remains unfinished.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.CallReturn.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
