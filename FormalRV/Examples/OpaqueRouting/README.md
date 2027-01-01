# OpaqueRouting: a call hides the routes inside it

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

These seven schedules overlap routes, gates and calls as far as the machine allows. Every file declares its machine with explicit units,
complete gadget service profiles, and both program resource bounds.

| Example | Routing capacity (qubits/µs) | Peak qubits | Written lower (ns) | Upper (ns) |
|---|---:|---:|---:|---:|
| disjoint | 4 | 3 | 1000 | 1200 |
| shared | 4 | 2 | 1000 | 2200 |
| routing_parallel | 4 | 4 | 1000 | 1200 |
| routing_capacity | 2 | 4 | 2000 | 2000 |
| fresh_after_call | 4 | 4 | 1000 | 2200 |
| whole_bundle | 5 | 4 | 1000 | 2200 |
| caller_bundle_survives | 4 | 3 | 1000 | 1200 |

The `pulse` gadget owns its qubit and one gate slot throughout its 1000 ns call, including
the gap between its two 100 ns gates. A disjoint caller route takes 1000 ns, followed by
a 200 ns CNOT: overlapping the route with the call gives 1200 ns. Sharing a borrowed
operand forces the call, route and gate to occur in sequence, giving 2200 ns.

The internal routing gadget moves two qubits in 1000 ns and reserves 2 qubits/µs for
its complete call window. Two disjoint routes fit simultaneously at 4 qubits/µs. With
2 qubits/µs, they occupy different windows; the caller's CNOT overlaps the second
route, producing a 2000 ns schedule. Both routes require 4000 units of routing-service
work, so every independently admitted reordering and retiming takes at least 2000 ns. The other printed lower bounds
use the mandatory 1000 ns routing latency and are intentionally weaker.

Opaque calls never export their internal route tokens through a resource profile.
A call retires every caller bundle that meets its complete borrowed or private
footprint. Disjoint bundles stay usable, and gates may follow a fresh caller route.
Every earlier user of a retired bundle finishes before the call starts. This is
conservative; the schedules are not claimed to be the shortest.

`whole_bundle` exercises a subtle case: routing inside a call touches data qubit 0,
which retires an old route on qubits 0, 1 and 2. A later gate on qubits 1 and 2 cannot
use that old token, despite having no operand in common with the call. The resource VM validates the mutated listing in which
the call starts 1 ns before that gate, and counts the gate in the report-only finding
`gate_without_route` of `protocol_findings`; it does the same for `fresh_after_call`
without its caller route. Refusing a gate without a live route is a rule of the Python VM
(`ROUTE_REQUIRED`), one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

The resource VM validates all seven files with the peaks and upper times of the table.
It refuses a call that borrows the caller route's operand (`QUBIT_BUSY`) and a halved
routing capacity (`CAPACITY_NOT_ADMITTED`). Six of the files and these controls are cases
of `ftq_vm/ocaml/test/cases/opaque_routing.cases`.

These are system programs without a `.qec` source. They prove nothing about the lowering or about
quantum equivalence under reordering.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
