# Concurrent gadget lifetime proofs

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These hand-calculated examples combine two separately checked gadget lifetime runs. The new
`LifetimeInterleaving.run_weave` theorem derives a canonical global run for any chronological
interleaving that preserves each component's instruction order and has disjoint full footprints.
No global lifetime run or VM result is a premise of that theorem.

| Example | Local peaks | Global peak | Last primitive (ns) | Source horizon (ns) |
|---|---|---:|---:|---:|
| private_parallel | 2 + 2 | 4 | 1100 | 1100 |
| private_staggered | 2 + 2 | 4 | 1600 | 1600 |
| factory_parallel | 3 + 3 | 6 | 6000 | 6000 |
| factory_private | 3 + 2 | 5 | 6000 | 6000 |
| borrowed_parallel | 1 + 1 | 2 | 600 | 1500 |

The private and factory calls explicitly release their allocations, including factory workspace.
The borrowed example starts from data qubits in a different order from the component partition:
the composition theorem preserves complete leases up to permutation, not an arbitrary ordering
of the allocation list. Each example proves every intermediate allocation fits its qubit bound
and preserves unique ownership. It also combines the full-call service profiles with the derived
qubit peak to conclude the canonical `MachineContract.check` for that same global run.

All local operations come from `CallServiceContract`, which binds the exact named source call,
arguments, canonical expansion, span and service profile. Local qubit peaks are checked against
the hand calculations and the named resource declarations. The ordinary full resource certificate
independently checks protocol admission, register bounds, timing and program specifications.

## A discovered admission gap

Primitive admission alone allowed two pulse calls on the same borrowed data qubit at 0 and
500 ns: the gates last 100 ns, while each encapsulated call lasts 1000 ns. The Python VM
rejected this (`CALL_OWNERSHIP`). The old Lean proof command accepted the actual invalid text.
The resource VM validates it and counts nothing for it in `protocol_findings`: it holds a
borrowed input per piece, from first to last use, and for call storage its semantics are the
rule of record (`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`).

`SourceOwnership` now retains source call boundaries and checks complete quantum footprints
before primitive materialization. Both resource proof commands require a `source_ownership`
certificate. The same invalid text now fails at this prerequisite. Calls also exclude outside
primitive instructions during their spans. Nested calls are checked within the parent's scope;
loop trips are all retained with their actual argument bindings and offsets. A release ordered
before a call at its starting timestamp is allowed; a release inside that call is not.

`Controls.lean` proves primitive admission of the counterexample and source-ownership refusal,
plus nested, loop, outside-use, and boundary controls. The same mutations of the real source
files are cases of `ftq_vm/ocaml/test/cases/lifetime_interleaving.cases`: the Python VM refuses
the shared-borrow, nested, loop and outside-use mutations (`CALL_OWNERSHIP`) and the resource VM
validates those four; the resource VM refuses the capacity, alias and budget controls
(`CAPACITY_NOT_ADMITTED`, `DOUBLE_ALLOCATION`, `PROGRAM_BUDGET`).

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

This establishes lifetime and service composition for disjoint concrete traces and source-call
quantum exclusion. It does not yet package all protocol, borrowed-return and classical-record
obligations into a complete reusable gadget contract. The source checker deliberately refuses
runtime guards. Symbolic scheduling, positive idle-maintenance admission, and universal quantum
compiler correctness remain separate unfinished obligations. Declared spans and resource upper
budgets are not schedule-independent runtime lower bounds.

The analogous service-capacity gap is now also closed at the command boundary:
`source_services` checks complete authored reservations for all nested calls and loop trips.
For example, two disjoint calls whose 100 ns gates do not overlap still require two gate slots
when their 1000 ns call spans overlap. This restriction follows the encapsulation contract.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.LifetimeInterleaving.Proofs
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
