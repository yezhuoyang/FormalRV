# CompactRouting: a routing loop scheduled once for every count

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Each iteration routes data qubits 0 and 1, calls a helper that routes qubits 2 and 3, and applies a CNOT to
qubits 0 and 1. A route of two qubits takes 1000 ns and reserves 2 qubits/us; the CNOT takes 200 ns.

[`fast.sysprog`](fast.sysprog) and [`slow.sysprog`](slow.sysprog) are outputs of the compiler test
[`compact_routing.ml`](../../../compiler/test/compact_routing.ml). The scheduler plans one iteration and keeps
the count `n` as a parameter:

```
for 0 <= i < n every 1200 ns:
  @0 ns  route  data[0:1]
  @0 ns  call internalRoute(2, 3)
  @1000 ns  CNOT  data[0:1]
```

| Listing | Routing capacity | Stated lower bound | Scheduled time | Qubits |
| --- | --- | --- | --- | --- |
| `fast.sysprog` | 4 qubits/us | 1000*n ns | 1200*n ns | 4 |
| `slow.sysprog` | 2 qubits/us | 2000*n ns | 2000*n ns | 4 |

At capacity 4 both routes overlap. At capacity 2 the helper runs after the first route and overlaps only the
CNOT. The lower bound is the total routing work divided by the capacity. It meets the schedule on the slow
machine; on the fast one a gap remains.

[`history.sysprog`](history.sysprog) is written by hand. It first prepares 25 ancillas beside the four data
qubits, which needs 25 qubits/us of preparation for 1000 ns, releases them, and starts two fast iterations at
2000 ns. The time is 2000 + 2 × 1200 = 4400 ns. The peak stays 4 + 25 = 29 after the release.

This path of the scheduler covers one loop whose iterations do the same work on data qubits. Other loops keep
their original schedule; loops with private ancillas are the subject of
[CompactGuardedFrames](../CompactGuardedFrames/README.md).

## Check

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
ftq_vm/ocaml/_build/default/resource_vm.exe FormalRV/Examples/CompactRouting/history.sysprog
```

The second command prints `RESOURCE_VALIDATED: 29 qubits; 4400 ns`. The cases in
[`compact_routing.cases`](../../../ftq_vm/ocaml/test/cases/compact_routing.cases) validate `fast` and `slow` for
`n` = 0, 1, 2, 7, 64, 2048 and 40000. The last count means 120,000 instructions and 40,000 calls, and gives
48,000,000 ns and 80,000,000 ns without expanding the loop. Changes of the listing give:

| Change | Resource VM |
|---|---|
| Half the routing capacity for `fast` | `CAPACITY_NOT_ADMITTED` |
| Iterations 1 ns closer together | `LOOP_BORROW_OVERLAP` (`fast`), `CAPACITY_NOT_ADMITTED` (`slow`) |
| No route before the CNOT | validated; reported as `gate_without_route` in `protocol_findings` |
| A stated lower bound of `1200*n` ns for `fast` | validated; lower bounds are not checked |

The Python VM refuses the last two (`ROUTE_REQUIRED`, `LOWER_BOUND_UNSUPPORTED`), see
[VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).
[`compact_boundary_memory.cases`](../../../ftq_vm/ocaml/test/cases/compact_boundary_memory.cases) adds a missing
release (`ANCILLA_LEAK`), too little preparation bandwidth (`CAPACITY_NOT_ADMITTED`) and a helper with a longer
window. No Lean module checks the files of this folder.
