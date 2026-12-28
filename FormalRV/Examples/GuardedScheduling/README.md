# GuardedScheduling: parallel schedules with guards

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The resource scheduler of the compiler (`compiler/lib/legacy_r2/resource_schedule.ml`) moves independent work
together until a capacity of the machine stops it. These seven listings show what it does with a `when`: the
selector transfer and the guarded body move as one block, with their relative times kept.
[`compiler/test/guarded_resource_schedule.ml`](../../../compiler/test/guarded_resource_schedule.ml) writes the
listings, given an output folder.

`fast.sysprog` has two independent branches. Each measures (300 ns), decodes (700 ns), reads its selector (500
ns) and applies `H` (1,000 ns) if the selector is 1:

```
@0 ns     measure  basis=Z  data[0]  -> c[0]
@0 ns     measure  basis=Z  data[1]  -> c[1]
@300 ns   c[0] -> decode_syndrome  rounds=1
@300 ns   c[1] -> decode_syndrome  rounds=1
@1000 ns  c[0] -> pauli_frame_update
when c[0]:
  @1500 ns  H  data[2]
@1000 ns  c[1] -> pauli_frame_update
when c[1]:
  @1500 ns  H  data[3]
```

A measurement needs 4 bits/us of classical bandwidth (1 bit in 300 ns, rounded up), a decoder and a selector 2
bits/us each.

| Listing | What differs | Time | Peak qubits | Paths |
|---|---|---:|---:|---:|
| `fast.sysprog` | 2 gate slots, 2 decoders, 8 bits/us | 2,500 ns | 4 | 4 |
| `gates_one.sysprog` | 1 gate slot | 3,500 ns | 4 | 4 |
| `decoder_one.sysprog` | 1 decoder | 3,200 ns | 4 | 4 |
| `classical_four.sysprog` | 4 bits/us | 2,800 ns | 4 | 4 |
| `closed_private.sysprog` | One branch; its body prepares, uses and releases one ancilla | 3,500 ns | 5 | 2 |
| `nested.sysprog` | A guard inside a guard | 3,000 ns | 4 | 3 |
| `opaque.sysprog` | Each guard is inside a gadget call | 2,500 ns | 4 | 4 |

- `gates_one`: the first `H` runs from 1,500 to 2,500 ns. The second selector fits in 2,000 to 2,500 ns, beside
  it, and the second `H` runs from 2,500 to 3,500 ns.
- `decoder_one`: the second decoder call moves from 300 to 1,000 ns, which adds 700 ns.
- `classical_four`: the second measurement waits for the first, which adds 300 ns.
- `closed_private`: preparation from 1,500 ns, `H` from 2,500 ns, release at 3,500 ns. The skipped path
  allocates nothing.
- `nested`: three paths, because a skipped outer guard never reaches the inner one.
- `opaque`: each call reserves its full span of 1,500 ns, also when its `H` is skipped. With one gate slot the
  two calls would run one after the other and end at 4,000 ns.

Every listing declares the lower bounds of 4 qubits and 700 ns: the initial data and one decoder call, which no
path skips. The upper bounds are those of the printed schedule; the scheduler does not claim the shortest one.

## Check this example

```sh
dune runtest --root ftq_vm/ocaml                                    # from the repository root
(cd compiler && dune build @test/runtest-guarded_resource_schedule)   # the scheduler on these programs
```

The resource VM validates the seven listings with the times and peaks of the table. It counts every guard as
taken and does not separate paths. The changed listings are in
`ftq_vm/ocaml/test/cases/guarded_scheduling.cases`:

| Change | Verdict |
|---|---|
| Fewer gate slots, decoders or bits/us than the schedule uses | `CAPACITY_NOT_ADMITTED` |
| `gates_one`, second selector and `H` 1 ns earlier | `CAPACITY_NOT_ADMITTED` |
| `closed_private`, release removed | `GUARD_RETURNS_STORAGE` |
| `opaque`, a gate on a qubit borrowed by a call | `QUBIT_BUSY` |
| A guard that names one record twice | `DUPLICATE_OPERAND` |
| Selector transfer removed, or moved into the body of another guard | Validated |
| Guarded body 1 ns before the end of its selector transfer | Validated |

The resource VM has no rule for the last two rows. The Python analysis `ftq_vm/guard_dependencies.py` refuses
them (`GUARD_SELECTOR_SERVICE`, `GUARD_NOT_READY`), by rules listed in
[`VM_RULES_PYTHON_ONLY_2026-10-11.md`](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

## Limits

- The scheduler does not reorder work inside a guard, and refuses a guard that would return an ancilla or
  release a borrowed qubit: it then keeps the input schedule.
- No Lean module checks the files of this folder. They start from a system program, so they say nothing about
  the lowering from `.qec`.
