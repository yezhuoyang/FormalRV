# Guarded scheduling

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These seven files are emitted by the OCaml resource scheduler test
`compiler/test/guarded_resource_schedule.ml`. Each includes its machine declaration and
program bounds, with explicit units. `opaque.sysprog` also declares its gadget contract.
They exercise scheduling after QEC lowering; they do not independently establish QEC lowering
correctness.

The scheduler groups a guard with its mandatory selector transfers. It preserves the guard's
single decision point and every internal relative timestamp, then schedules that whole region
beside independent instructions or calls. It reserves the region's full qubit footprint and
private storage peak. Its service calendar separates selector transfers from conditional
work, conservatively including every possible child branch. Conditional private allocations
must be released before returning; a guard
cannot implicitly export an allocation or release a borrowed qubit. Called gadget definitions
and their declared reservation windows are preserved.

## Hand calculations and independent execution

Each of the first four examples has two independent branches. A branch measures for 300 ns,
decodes for 700 ns, transfers its guard selector for 500 ns, and conditionally applies H for
1000 ns. Classical traffic is reserved at the rounded-up rate for each instruction window:
one measurement needs 4 bits/us, a decoder needs 2 bits/us, and a selector needs 2 bits/us.

| File | Changed capacity | Maximum path time | Maximum live qubits | Paths |
| --- | --- | --- | --- | --- |
| `fast.sysprog` | Gates 2, decoders 2, classical 8 bits/us | 2500 ns | 4 | 4 |
| `gates_one.sysprog` | Gates 1 | 3500 ns | 4 | 4 |
| `decoder_one.sysprog` | Decoders 1 | 3200 ns | 4 | 4 |
| `classical_four.sysprog` | Classical 4 bits/us | 2800 ns | 4 | 4 |
| `closed_private.sysprog` | One conditional ancilla allocation and release | 3500 ns | 5 | 2 |
| `nested.sysprog` | Guard inside a guard | 3000 ns | 4 | 3 |
| `opaque.sysprog` | Two disjoint guarded gadget calls | 2500 ns | 4 | 4 |

The fast branches coincide. With one decoder, the second decode moves from 300 to 1000 ns,
adding 700 ns to its completion. With 4 bits/us, the two measurements serialize; the second
starts at 300 ns, adding 300 ns. With one gate slot, the first selector occupies
[1000, 1500) ns and H occupies [1500, 2500) ns. The second selector fits in [2000, 2500) ns,
and its H runs in [2500, 3500) ns. This removes the previous 500 ns scheduling slack.
Moving that second region 1 ns earlier still satisfies its selector dependency, but violates
gate capacity for 1 ns; the resource VM refuses it (`CAPACITY_NOT_ADMITTED`). No global
optimality is claimed.

The search checks every future service interval before starting a region, then considers
phase-boundary alignments when choosing its next start time. It cannot admit a future gate
conflict just because the selector phase currently uses no gate. All six service axes use
the same calendar check, retaining the existing traffic quantities and rates. Adjacent equal
phases are combined. Gadget calls remain opaque: their complete declared service profile is
reserved throughout the call, including time when their own internal guard skips work. With
one gate slot, the two opaque calls therefore still require 4000 ns.

The private example allocates one ancilla at 1500 ns, prepares it for 1000 ns, uses it for
1000 ns, and releases it at 3500 ns. The skipped path allocates nothing. The nested example
has three paths because a skipped outer guard never reaches the inner decision. Each opaque
call owns its borrowed data qubit and full 1500 ns reservation even when its H is skipped.

All examples declare lower bounds of 4 qubits and 700 ns. Those are valid, deliberately
non-tight floors from initial data storage and a mandatory decoding instruction. Optional H
work cannot justify a lower bound that must hold on skipped paths. The upper bounds refer to
the concrete emitted schedules.

The resource VM validates all seven files with the times and peaks of the table; it charges
every guard as taken and does not separate the 25 paths. It refuses a removed release
(`GUARD_RETURNS_STORAGE`), an overloaded capacity (`CAPACITY_NOT_ADMITTED`), and a touch of a
skipped gadget's borrowed qubit (`QUBIT_BUSY`). It validates the files with a removed selector
transfer and with a guarded body started 1 ns early, and counts nothing for them in
`protocol_findings`: the selector service and the readiness fence are rules of the Python guard
analysis `ftq_vm/guard_dependencies.py` (`GUARD_SELECTOR_SERVICE`, `GUARD_NOT_READY`), listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are cases of
`ftq_vm/ocaml/test/cases/guarded_scheduling.cases`.

## Lean proof scope

No Lean module checks the files of this folder.

The added controls use a selector loop whose records
and completion times differ by iteration, repeated selector traffic, a 1 ns latency increase,
and an attempted transfer from a conditional body into a later guard. The resource VM has no
guard rule. It validates the selector loop, and also the files with the latency increase, with
the conditional transfer, and with the loop's guarded body started before the last transfer
completes, which the Python guard analysis refuses (`GUARD_NOT_READY`,
`GUARD_SELECTOR_SERVICE`); it counts nothing for them. It refuses a guard that names one
selector key twice (`DUPLICATE_OPERAND`), with or without the repeated transfer, which the
Python analysis admits once the transfer is repeated. These are cases of
`ftq_vm/ocaml/test/cases/guarded_scheduling.cases`.

The compiler stress test also groups and translates a 100,000-instruction guarded body using
explicit traversal stacks, checks all translated timestamps, and preserves its single scope.
Those instructions normalize to two service phases, including the selector transfer.
This checks traversal scalability, not symbolic guarded-loop optimization. General machine-aware
symbolic guarded scheduling, conditional return interfaces, optimization inside guarded regions,
universal executable QEC/SSA compiler correctness, continuous idle maintenance, and the three
paper proofs remain open.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
