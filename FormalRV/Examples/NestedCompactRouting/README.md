# Nested compact routing

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Both `.sysprog` files are actual outputs of the OCaml resource scheduler. They retain two
rectangular symbolic loops, a gadget call and caller system instructions. The compiler
schedules the leaf once and derives each enclosing period from its inner trip count.
Changing the witness does not change the selected schedule or expand the loop body.

| File | Routing bandwidth | Written lower time | Concrete upper time | Peak qubits |
| --- | --- | --- | --- | --- |
| `fast.sysprog` | 4 qubits/us | `1000*n*m` ns | `1200*n*m` ns | 4 |
| `slow.sysprog` | 2 qubits/us | `2000*n*m` ns | `2000*n*m` ns | 4 |

All four data qubits are declared initially, including when a dimension is zero. An empty
iteration space takes zero time. The slower machine's upper and lower times coincide; the
faster machine has a valid but potentially non-tight lower bound from routing work.

Each leaf routes data 0 and 1, calls `internalRoute(2, 3)`, then applies CNOT to 0 and 1.
The caller's route and the gadget may overlap only on the faster machine. The gadget owns
both of its qubits throughout its 1000 ns call span and reserves 2 qubits/us of routing
capacity for that span. It exports no routing permission to the caller.

This fixture exercises positive routing and gate
demand; its factory, decoder, classical and ancilla preparation demands are explicitly zero.
The independent VM suite supplies the tests with positive demand on those other resources.

Validation includes:

- Six nested-loop tests, the cases of `ftq_vm/ocaml/test/cases/nested_compact_routing.cases`.
  The resource VM validates eight rectangles per machine with the times of the table. It
  refuses an outer period one nanosecond short (`LOOP_BORROW_OVERLAP` on the fast machine,
  `CAPACITY_NOT_ADMITTED` on the slow one) and a halved routing bandwidth
  (`CAPACITY_NOT_ADMITTED`). It validates the listing without the caller route, counting its
  six gates in the report-only finding `gate_without_route`, and the listing whose written
  lower bound is the upper time, counting nothing. A missing route and unsupported lower-bound
  evidence are refused by the Python VM (`ROUTE_REQUIRED`, `LOWER_BOUND_UNSUPPORTED`), under
  rules listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.
- 120,000 instructions and 40,000 gadget calls per machine at `n=m=200`, as the resource VM
  counts them without expanding the loops. Its run-time bounds are exactly 48,000,000 ns and
  80,000,000 ns, with peak 4 qubits. These two runs are cases of the same file.
- OCaml tests for two and three loop levels, billion-trip witnesses, unsafe period bounds,
  counter-dependent bodies, triangular loops and mismatched symbolic factors.
- Existing scheduler, 100,000-instruction scaling, opaque routing, single compact loop and
  scheduled syndrome-extraction regressions.

The current compact optimization requires a rectangular loop spine and a closed data-only
leaf. Arbitrary guards, ragged loops, counter-dependent work and repeated private SSA
identities remain outside this optimization. Unsupported cases retain their original input
schedule and still require admission. Three-level loops have compiler tests. This is not a universal proof of the OCaml
QEC lowering implementation, nor a complete paper resource proof.

The compiler test that emits these sources is `compiler/test/nested_compact_routing.ml`.

## Check this example

Run the resource VM's tests from the repository root; this example's cases are
[nested_compact_routing.cases](../../../ftq_vm/ocaml/test/cases/nested_compact_routing.cases):

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
