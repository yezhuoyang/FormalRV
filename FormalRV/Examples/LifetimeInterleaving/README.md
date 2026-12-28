# LifetimeInterleaving: two calls at the same time

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

Two gadgets that are checked separately run at the same time on different qubits. Their peaks add. In
`private_staggered.sysprog` the second call starts while the first still holds its two ancillas:

```
gadget preparePair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1100 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  H  ancilla[base]
  @1100 ns  release_ancilla  count=2  ancilla[base:base + 1]
program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  call preparePair(0)
  @500 ns  call preparePair(2)
```

| Listing | Calls | Peaks | Program peak | Last operation ends | Program ends |
|---|---|---|---:|---:|---:|
| `private_parallel` | Two `preparePair`, both at 0 ns | 2 + 2 | 4 | 1,100 ns | 1,100 ns |
| `private_staggered` | The same, 500 ns apart | 2 + 2 | 4 | 1,600 ns | 1,600 ns |
| `factory_parallel` | Two magic states, each with two qubits of workspace | 3 + 3 | 6 | 6,000 ns | 6,000 ns |
| `factory_private` | One magic state and one `preparePair` | 3 + 2 | 5 | 6,000 ns | 6,000 ns |
| `borrowed_parallel` | Two gates of 100 ns in calls of 1,000 ns, 500 ns apart | 1 + 1 | 2 | 600 ns | 1,500 ns |

Services add in the same way, for the whole span of a call: `borrowed_parallel` needs two gate slots, although
its two gates never overlap.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
lake build FormalRV.QParamSpecSys.Execution.LifetimeInterleaving
```

The resource VM validates the five listings with these peaks and ends. The changed listings are in
`ftq_vm/ocaml/test/cases/lifetime_interleaving.cases`; three of them start from
[`GadgetServices`](../GadgetServices/).

| Change | Resource VM |
|---|---|
| A machine with one qubit less than the two peaks, or with one factory for two magic states | `CAPACITY_NOT_ADMITTED` |
| Both calls on the same private ancillas | `DOUBLE_ALLOCATION` |
| A program budget equal to one of the two peaks | `PROGRAM_BUDGET` |
| Two overlapping calls on one borrowed data qubit, whose gates do not overlap; also in a nested call or a loop | Validated |
| A gate of the caller on a data qubit that a running call borrows and does not use at that moment | Validated |

## Whole calls or single operations

The last two rows depend on what a call holds. The resource VM holds a borrowed qubit from its first to its last
use in the call. The Python VM holds it for the whole span and refuses these listings (`CALL_OWNERSHIP`, one of
the rules listed in
[`VM_RULES_PYTHON_ONLY_2026-10-11.md`](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)). So do the
Lean commands `sys_certify_resources` and `sys_certify_scheduled_resources`: they ask for the whole-span
condition of [`SourceOwnership.lean`](../../QParamSpecSys/SourceChecks/SourceOwnership.lean).

The general statement for two calls is the theorem `run_weave` of
[`LifetimeInterleaving.lean`](../../QParamSpecSys/Execution/LifetimeInterleaving.lean). If two operation lists
are accepted alone and use disjoint qubits, every merge of them in time order is accepted, and its peak is at
most the sum of the two peaks. No Lean module reads the five listings.
