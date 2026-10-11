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
the concrete emitted schedules; the lower proof quantifies over independently admitted
reorderings and retimings with the same instruction payloads on each path.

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

`Resources.lean` reads the actual first four files and proves their 16 path instances. It
binds the full machine declaration, written upper and lower bounds, and register declarations;
checks historical allocation/record SSA; and supplies a strict physical resource certificate
for each path. Source order need not be chronological: an explicit indexed ordering preserves
every occurrence and every quantum and record stream before the strict checker runs. The
canonical checker accounts for all six service axes, operation latency, protocol readiness,
ownership and allocation closure. The proof also shows that lowering gate, decoder, classical
or qubit capacity rejects the fast schedule, and increasing decoder latency by 1 ns rejects it.

The lower-bound candidate domain is nonempty: the admitted upper schedule is itself a
candidate. The actual physical instrument succeeds for every input state, and every traced
successful outcome belongs to one of the proved source paths.

`Admission.lean` adds whole-source guard dependency plans for all seven actual files. Its
`end_to_end` theorem joins the four call-free machine variants' guard plans, actual successful
physical execution, full declarations, historical SSA, indexed resource certificates and
written upper/lower bounds. `physical_ordering` also proves that the chronological path order
preserves the original path's full physical instrument. The existing `VMResources.Certificate`
type requires unconditional materialization; this guarded theorem combines source plans with
the same canonical per-path physical checker. It does not weaken that checker or replace its
machine/protocol rules. The private, nested and opaque fixtures now have Lean guard dependency
plans and are validated by the resource VM; their new complete Lean resource proofs are still
pending.

`SystemGuardProgram` tracks immediately preceding selector transfers through original sequences
and counted loops. Their lexical environments and offsets remain attached to the events. A
guard requires a nonempty suffix with exactly the predicate's traffic multiplicities, timed
classical-only services, and a readiness fence over its complete body. `Plan.trailing` proves
that these transfers occur in every permitted execution history. `Receipt.actual_body` proves
that actual successful execution, including opaque descendants, respects every transfer's
completion time. Conditional bodies and calls cannot donate speculative transfers to a later
guard. Predicate groups remain unchanged, including repeated keys and empty groups.

`SystemGuardRegistry` binds opaque contracts to the actual gadget lookup, arity, argument
valuation, globals and absolute call start. Call depth decreases, and missing or unresolved
contracts fail admission. Its finite inference routine is a convenience checker; large callers
can supply saved local families directly to `SystemGuardProgram.build`. `repeated_plan` proves
the guard dependency layer for every natural loop count from one saved local proof, without
enumerating branch assignments. This alone is not a resource theorem for those repetitions.

The added controls compare Lean with the Python guard analysis on a selector loop whose records
and completion times differ by iteration, repeated selector traffic, a 1 ns latency increase,
and an attempted transfer from a conditional body into a later guard. The resource VM has no
guard rule. It validates the selector loop, and also the files with the latency increase, with
the conditional transfer, and with the loop's guarded body started before the last transfer
completes, which the Python guard analysis refuses (`GUARD_NOT_READY`,
`GUARD_SELECTOR_SERVICE`); it counts nothing for them. It refuses a guard that names one
selector key twice (`DUPLICATE_OPERAND`), with or without the repeated transfer, which the
Python analysis admits once the transfer is repeated. These are cases of
`ftq_vm/ocaml/test/cases/guarded_scheduling.cases`.

`ScopedInstrumentSchedule.scheduled` is a general theorem for reordering whole source scopes
using their saved local quantum contracts. Scopes may contain guards, loops and opaque calls.
The caller supplies exact occurrence ordering, local success and commutation for reversed
pairs; it need not enumerate child outcomes. It preserves the full outcome multiset and guard
snapshot semantics. Resource admission is a separate obligation. This theorem does not yet
automatically certify every ordering or timestamp change selected by the executable OCaml pass.

The compiler stress test also groups and translates a 100,000-instruction guarded body using
explicit traversal stacks, checks all translated timestamps, and preserves its single scope.
Those instructions normalize to two service phases, including the selector transfer.
This checks traversal scalability, not symbolic guarded-loop optimization. General machine-aware
symbolic guarded scheduling, conditional return interfaces, optimization inside guarded regions,
universal executable QEC/SSA compiler correctness, continuous idle maintenance, and the three
paper proofs remain open.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.GuardedScheduling.Resources
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
