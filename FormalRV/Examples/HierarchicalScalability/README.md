# HierarchicalScalability: loops scheduled without unrolling them

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The compiler schedules a rectangular loop nest once per loop body, keeps the call inside it, and derives the periods of
the loops. The work does not grow with the number of trips. These two listings have the trip counts 2 and 3 as
literals; [`NestedCompactRouting`](../NestedCompactRouting/README.md) has the same nest with parameters.

`literal_fast.sysprog`:

```
gadget internalRoute[data: 2, ancilla: 0, c: 0, syndrome: 0](a, b) spans 1000 ns:
  @0 ns  route  data[a], data[b]
program[data: 4, ancilla: 0, c: 0, syndrome: 0]:
  for 0 <= i < 2 every 3600 ns:
    for 0 <= j < 3 every 1200 ns:
      @0 ns  route  data[0:1]
      @0 ns  call internalRoute(2, 3)
      @1000 ns  CNOT  data[0:1]
```

Each route moves two qubits in 1,000 ns and the `CNOT` takes 200 ns. At 4 qubits/us the two routes run together and a
trip takes 1,200 ns. At 2 qubits/us the call starts after the first route, beside the `CNOT`, and a trip takes 2,000 ns.

| Listing | Routing capacity | Completion, 6 trips | Peak | Written lower bound |
|---|---:|---:|---:|---:|
| `literal_fast.sysprog` | 4 qubits/us | 7,200 ns | 4 qubits | 6,000 ns |
| `literal_slow.sysprog` | 2 qubits/us | 12,000 ns | 4 qubits | 12,000 ns |

## Check this example

From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/HierarchicalScalability/literal_fast.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/HierarchicalScalability/literal_slow.sysprog --json --validate-resources
(cd compiler && dune build @test/runtest-nested_compact_routing)
```

The resource VM validates both listings with the completion and the peak of the table. The compiler test writes the
listings, given an output folder. It also schedules nests with a trip count of zero, with one billion trips, and with
1,000,000 times 1,000 trips; each output stays below 4,000 bytes.

A triangular loop, or a loop whose body uses other qubits in each trip, keeps the schedule it came with. The resource VM
then decides whether that schedule fits its budget.

No case of `ftq_vm/ocaml/test/cases/` reads the two listings; the parametric nest is tested in
[`nested_compact_routing.cases`](../../../ftq_vm/ocaml/test/cases/nested_compact_routing.cases). No Lean module checks the
files of this folder.
