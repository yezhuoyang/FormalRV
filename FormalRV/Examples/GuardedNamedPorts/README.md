# Guarded calls with fixed borrowed data ports

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

A call borrows every declared data port for its whole interval, including branches that never touch a port. Two callers cannot become disjoint merely because one branch skipped its operations. These handwritten fixtures isolate named-port ownership and resource reservations.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These hand-authored SysProg inputs isolate a boundary rule: a gadget borrows every declared
data port throughout its full call, including branches that never touch that port.
They are system-level tests, not outputs certified against a QEC source.

The caller measures data[0], decodes c[0], and calls batch(1,0,2). Batch calls optional(1,0)
and optional(2,0) sequentially. Each optional call reads the decoded selector, then either
applies H or skips it. An independent caller H on data[3] overlaps the batch reservation.
The global n=0 must not override the batch's actual n=2. There are four conservative
syntactic paths; actual quantum record correlations can restrict which paths occur.

| Quantity | fast.sysprog | slow.sysprog |
|---|---:|---:|
| Physical H | 125 ns | 275 ns |
| Measurement | 300 ns | 1,100 ns |
| Decode | 2,000 ns | 7,000 ns |
| Selector read | 250 ns | 800 ns |
| Classical capacity | 4 bits/us | 2 bits/us |
| One optional call span | 1,000 ns | 1,600 ns |
| Batch start | 2,300 ns | 8,100 ns |
| Latest physical finish | 3,675 ns | 10,775 ns |
| Written reservation upper bound | 4,300 ns | 11,300 ns |
| Written lower bound | 2,000 ns | 7,000 ns |
| Initial and peak physical qubits | 4 | 4 |

The selector transfers one bit. Integer reservation rates are ceil(1000/250)=4 and
ceil(1000/800)=2 bits/us. Each rate is charged throughout that instruction's half-open
window. The Python guard-path analysis derives stronger causality floors of 2,300 and 8,100 ns.
Those stronger values are audit evidence. No scheduling optimality is asserted.

The resource VM validates both files with the written reservation upper bounds, 4,300 and
11,300 ns, and four qubits. It refuses a reduced parent qubit budget (`GADGET_BUDGET`), a
reduced gate capacity, classical capacity or decoder count (`CAPACITY_NOT_ADMITTED`), and
capture of a caller's loop variable in a callee specification (`UNBOUND_PARAMETER`). It
validates either file with the external H changed to data[1] and counts nothing for it, and it
validates the fast file without the decoding and counts the selector bit in the report-only
finding `read_before_decode` of `protocol_findings`. Full-window ownership of a borrowed port and
decoding before a read are rules of the Python VM (`CALL_OWNERSHIP`, `DECODE_REQUIRED`), listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/guarded_named_ports.cases`. Routing, ancilla and factory parameters are
explicit but these particular fixtures do not execute those services; the broader regression
suite covers them.

Run from the repository root:

```text
python3 -m ftq_vm.guard_paths FormalRV/Examples/GuardedNamedPorts/fast.sysprog
python3 -m ftq_vm.guard_paths FormalRV/Examples/GuardedNamedPorts/slow.sysprog
dune runtest --root ftq_vm/ocaml
```

This checkpoint
does not complete general guarded scheduling/proof synthesis, continuous idle protection,
universal QEC compiler quantum/SSA correctness, or any complete paper resource proof.

The resource VM refuses two overlapping children
borrowing the same skipped port (`LOOP_BORROW_OVERLAP`) and a child service profile exceeding
the parent's profile even when its gates are skipped (`GADGET_PROFILE_NOT_ADMITTED`). It
validates the files in which idle private child workspace exceeds the parent's budget, and
counts nothing for them in `protocol_findings`; that budget rule is the Python VM's
(`GADGET_MEMORY_BUDGET`), one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/guarded_hierarchy.cases`.

The actual files `scoped_fast.sysprog` and `scoped_slow.sysprog` replace the original root call
with a one-iteration caller loop at i=3 and arguments (i-2,0,i-1).

The Python guard-path analysis admits all four conservative paths of each scoped file, and the
resource VM validates both with the bounds of the original files (4,300 and 11,300 ns, four
qubits; cases of `ftq_vm/ocaml/test/cases/guarded_registry.cases`).

| Delayed source | Added delay | Latest physical finish | Written upper | Written lower | Peak |
|---|---:|---:|---:|---:|---:|
| epoch_fast.sysprog | 137 ns | 3,812 ns | 4,437 ns | 2,000 ns | 4 qubits |
| epoch_slow.sysprog | 10,003 ns | 20,778 ns | 21,303 ns | 7,000 ns | 4 qubits |

The latest physical finish is the largest finish over the guard paths, as the Python guard-path
analysis computes it. The resource VM validates both delayed sources; its run-time bounds are
the written upper bounds, 4,437 and 21,303 ns, with four qubits. Shifted by 137 ns, the 25
existing single-parameter cases keep their service peaks under the resource VM, and each shifted
parameter violation is still refused, including variable-size bandwidth requests. The resource
VM validates the delayed guarded sources without the decoding, counting the selector bit in the
report-only finding `read_before_decode`, and with overlapping borrowed ports, counting nothing;
both are refused by the Python VM (`DECODE_REQUIRED`, `CALL_OWNERSHIP`), under rules listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/guarded_clock.cases`. The stronger causal floors of the Python
guard-path analysis remain 2,300 ns and 8,100 ns.

The added controls move all existing GadgetServices positive cases by 137 ns and 10,003 ns,
preserving private workspace, physical completion, reservation horizons and service peaks.
They reject each deficient factory service axis and a parent budget below its child reservations.

New controls remove an allocation, a release, a route and a decoding at three epochs. The
resource VM refuses the missing allocation (`USE_BEFORE_ALLOCATION`) and the missing release
(`ANCILLA_LEAK`) at each epoch. It validates the listings without the route and without the
decoding and counts them in the report-only findings `gate_without_route` and
`read_before_decode` (with `syndrome_never_decoded`). A zero-trip call loop keeps a zero
completion horizon. The resource VM also validates both delayed guarded files when their chosen
upper horizon is written as the lower bound, and counts nothing for them. Routes, decoding
before a read and lower-bound evidence are rules of the Python VM (`ROUTE_REQUIRED`,
`DECODE_REQUIRED`, `LOWER_BOUND_UNSUPPORTED`), listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/canonical_clock.cases`.

</details>
