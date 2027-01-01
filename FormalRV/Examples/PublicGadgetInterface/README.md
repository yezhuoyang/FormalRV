# PublicGadgetInterface: what a gadget borrows, keeps and returns

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A gadget's `spec` can name the qubits and records that cross the call boundary, in a `resource_interface` clause after
`resource`. In [`parallel_returns.sysprog`](parallel_returns.sysprog) two calls prepare one ancilla each and hand it to
the caller:

```
spec prepareReturn:
  resource { qubits: 1 total, runtime: 1000 ns, …, ancilla_bandwidth: 1 qubits/us, returned_ancilla_qubits: 1 total }
  resource_interface { borrows: none; private: ancilla[base]; returns: ancilla[base]; private_qubits: 1 total; reads: none; controls: none; writes: none; pending: none; decodes: none; routing: local }

gadget prepareReturn[data: 0, ancilla: 1, c: 0, syndrome: 0](base) spans 1000 ns:
  @0 ns  request_ancilla  count=1  ancilla[base]

program[data: 0, ancilla: 2, c: 0, syndrome: 0]:
  @0 ns  call prepareReturn(0)
  @0 ns  call prepareReturn(1)
  @1000 ns  H  ancilla[0]
  @1000 ns  H  ancilla[1]
  @1100 ns  release_ancilla  count=1  ancilla[0]
  @1100 ns  release_ancilla  count=1  ancilla[1]
```

The calls run from 0 to 1,000 ns, the gates to 1,100 ns, and the program releases what it received: 2 qubits, 1,100 ns.

## The clause

It stands on one line and has all ten fields; `none` is the empty set. Ranges are inclusive, as everywhere in a listing.
Expressions may use the gadget's parameters and the program's parameters.

| Field | Meaning |
|---|---|
| `borrows` | Qubits of the caller that the gadget uses; reserved for the whole call, never released by the gadget |
| `private` | All other qubit names it uses: ancillas, magic states, factory workspace, those of nested calls |
| `returns` | The private qubits handed to the caller at the end; the gadget releases all others itself |
| `private_qubits` | The most private qubits held at once, in addition to the borrowed ones, with the unit `total` |
| `reads` | Records read before the gadget writes them |
| `controls` | The part of `reads` that must already be decoded, such as the input of a frame update |
| `writes` | All records the gadget writes, nested calls included |
| `pending` | Written syndrome records that are not yet decoded at the end |
| `decodes` | All records the gadget decodes, its own or those of the caller |
| `routing` | Always `local`: the gadget relies on no route made by the caller, and the caller on none made inside |

`private` counts names and `private_qubits` counts qubits: a gadget that releases an ancilla and allocates another uses
two names and one qubit.

The `resource` clause gives the qubits, the runtime and the six services: gates, factories, decoders, classical, routing
and ancilla bandwidth. A call reserves them for its whole span. Two calls overlap only if the machine has room for the
sum. Returned qubits are available when the call ends.

## Who checks the clause

| Tool | Check |
|---|---|
| Compiler | Accepts the clause in a system contract, checks its form, copies it to the listing |
| Resource VM | Checks the resources of the program, not the clause; with `--require-specs`, only the field names |
| Python VM | Compares every field with the execution; refusal `GADGET_INTERFACE` or `GADGET_ROUTE_REQUIRED` |

The clause describes resources. It says nothing about the quantum state of a returned qubit, for example whether it is a
good magic state.

## Check this example

From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog --json --validate-resources
python3 -m ftq_vm.sysprog FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog --require-public-interfaces
python3 -m unittest ftq_vm.test_public_interface
dune runtest --root ftq_vm/ocaml
(cd compiler && dune build @test/qec_to_sys/runtest-system_contract_input)
```

With `--require-public-interfaces` the Python VM refuses a listing in which some gadget has no clause; its JSON output
always lists such gadgets. `ftq_vm/test_public_interface.py` changes the clause in fifteen ways, each refused, and tests
nested calls, imported records and routes. `ftq_vm/ocaml/test/cases/public_interface.cases` runs the same listings
through the resource VM, which validates the fifteen false clauses and refuses a machine that prepares only 1 qubit/us
(`CAPACITY_NOT_ADMITTED`). [The list of rules that only the Python VM
has](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md) includes this one. No Lean module checks the files of
this folder.
