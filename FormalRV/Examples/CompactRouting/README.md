# Compact routing loop audit

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`fast.sysprog` and `slow.sysprog` are actual outputs of `compiler/test/compact_routing.ml`.
The scheduler keeps the
symbolic count `n` and schedules one closed iteration. It does not expand the loop or
specialize it to the printed witness. Both files include explicit units, a machine
declaration, a gadget contract and program upper/lower bounds.

| Machine | Routing capacity | Written time lower bound | Written scheduled upper bound | Qubits |
| --- | --- | --- | --- | --- |
| `fast.sysprog` | 4 qubits/us | 1000*n ns | 1200*n ns | exactly 4 |
| `slow.sysprog` | 2 qubits/us | 2000*n ns | 2000*n ns | exactly 4 |

Each iteration routes caller qubits 0 and 1, calls `internalRoute(2, 3)`, and applies
a CNOT to caller qubits 0 and 1. Each two-qubit route lasts 1000 ns and reserves
2 qubits/us. The helper reserves qubits 2 and 3 throughout its call. The CNOT takes
200 ns after the caller route. With capacity 4, both routes overlap; with capacity
2, the helper route overlaps only the CNOT. The lower bound is obtained from total
routing work and machine capacity for every admitted schedule, independently of
the chosen loop period. The fast lower bound is conservative; global optimality
is not claimed.

## Proof scope

No Lean module checks the files of this folder.

`history.sysprog` is a separate hand-calculated example. It prepares 25 ancillas
alongside four data qubits, releases them, and then performs two fast iterations.
The earlier allocation
remains part of the historical maximum after release. Preparing the 25 ancillas in
1000 ns requires the declared 25 qubits/us ancilla bandwidth.

The new scheduling path handles one root symbolic loop with a closed, data-only
iteration. Counter-dependent work/operands, repeated private identities, classical
record writes, nested symbolic scheduling and symbolic gadget resource fields
remain outside that path. Unsupported cases retain their original schedule and
still require independent admission. These fixtures exercise the SysProg scheduler
AST; they do not establish universal correctness of the QEC lowering frontend.

## Independent checks

The resource VM validates counts 0, 1, 2, 7, 64 and 2048 on both machines, with
`1200*n` and `2000*n` ns and 4 qubits. It refuses a halved routing capacity
(`CAPACITY_NOT_ADMITTED`) and an iteration period one nanosecond short
(`LOOP_BORROW_OVERLAP` on the fast machine, `CAPACITY_NOT_ADMITTED` on the slow
one). It validates the listing without the caller route and counts its three gates
in the report-only finding `gate_without_route` of `protocol_findings`. It also
validates a written lower bound of `1200*n` ns on the fast machine and counts
nothing for it. A missing route and unsupported lower-bound evidence are refused
by the Python VM (`ROUTE_REQUIRED`, `LOWER_BOUND_UNSUPPORTED`); both rules are
listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the
cases of `ftq_vm/ocaml/test/cases/compact_routing.cases`. At count 40000, the
resource VM counts 120000 instructions and 40000 opaque calls for each source
and bounds the run time at 48,000,000 ns on the fast machine and 80,000,000 ns on
the slow machine, with 4 qubits on both, without expanding the loop; these two runs
are cases of the same file.

The compiler test also confirms that changing the witness to one billion does not
expand or specialize the output. No complete paper resource proof is
established by this checkpoint.

At the subsequent memory/service composition checkpoint, the resource VM refuses
an insufficient ancilla preparation bandwidth (`CAPACITY_NOT_ADMITTED`) and a
missing release (`ANCILLA_LEAK`). It validates the listing that reuses borrowed
qubits during a helper's internal idle gap and counts nothing for it; whole-call
ownership is a rule of the Python VM (`CALL_OWNERSHIP`), listed in the same
document. For a valid longer helper window, whose physical work completes at
3200 ns, the VM's run-time bound is the reserved return horizon of 4000 ns. These
are the cases of `ftq_vm/ocaml/test/cases/compact_boundary_memory.cases`. This
checkpoint does not turn the earlier restricted scheduler into a general symbolic
scheduler.

## Source contract clock transport

The independent VM checks shifts of 0, 137 and one billion nanoseconds, including
nested ancilla returns and explicit factory workspace release. It rejects use of
a returned ancilla one nanosecond early and a machine with only two qubits for a
three-qubit magic production contract (cases of
`ftq_vm/ocaml/test/cases/source_clock_transport.cases`).

## Source contract specification transport

The VM rejects a genuinely decreased ancilla bandwidth,
an incorrect private return count, a zero program qubit budget, and a 1099 ns runtime bound
(cases of `ftq_vm/ocaml/test/cases/source_field_transport.cases`).

## Full admission for every count

New tests translate calls by 0, 137 and one billion ns: release at return is
accepted, release one ns early and use during an internal idle gap are rejected,
and disjoint calls still require enough gate slots and ancilla preparation
bandwidth.

The slow configuration has matching written lower and upper bounds of `2000*n` ns.
The fast bounds remain `1000*n` through `1200*n` ns; its lower bound is conservative.
General symbolic/guarded
scheduling, universal QEC/SSA compiler correctness, continuous positive idle
protection and complete paper proofs remain open.

## Check this example

Run the resource VM's tests from the repository root; this example's cases are
[compact_routing.cases](../../../ftq_vm/ocaml/test/cases/compact_routing.cases):

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
