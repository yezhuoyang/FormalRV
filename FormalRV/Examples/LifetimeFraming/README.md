# LifetimeFraming: a call beside the qubits of its caller

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A gadget is checked by itself, and then called by a program that already holds other qubits. The peak of the
program must count both. Five listings, written by hand, show it.

`retained_frame.sysprog`: the caller holds two ancillas while the gadget prepares and releases two others.

```
gadget preparePair[data: 0, ancilla: 2, c: 0, syndrome: 0](base) spans 1100 ns:
  @0 ns  request_ancilla  count=2  ancilla[base:base + 1]
  @1000 ns  H  ancilla[base]
  @1100 ns  release_ancilla  count=2  ancilla[base:base + 1]
program[data: 0, ancilla: 4, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=2  ancilla[0:1]
  @1000 ns  call preparePair(2)
  @2100 ns  release_ancilla  count=2  ancilla[0:1]
```

| Listing | What the caller holds, what the gadget uses | Peak of the gadget | Peak of the program | Last operation ends | Program ends |
|---|---|---:|---:|---:|---:|
| `data_frame` | Three data qubits; a gate on one of them in a call of 1,000 ns | 1 | 3 | 100 ns | 1,000 ns |
| `private_frame` | Three data qubits; two private ancillas | 2 | 5 | 1,200 ns | 1,200 ns |
| `factory_frame` | Two data qubits; a magic state and two qubits of factory workspace | 3 | 5 | 6,000 ns | 6,000 ns |
| `retained_frame` | Two ancillas; two others | 2 | 4 | 2,100 ns | 2,100 ns |
| `history_frame` | Five ancillas, released before the call; two | 2 | 5 | 2,100 ns | 2,100 ns |

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
lake build FormalRV.QParamSpecSys.Execution.LifetimeFraming
```

The resource VM validates the five listings with these peaks and ends. It refuses the changed listings of
`ftq_vm/ocaml/test/cases/lifetime_framing.cases`:

| Change | Refusal |
|---|---|
| `retained_frame` calls `preparePair(0)`: the names the caller holds | `DOUBLE_ALLOCATION` |
| `private_frame` or `factory_frame` on a machine with 4 qubits | `CAPACITY_NOT_ADMITTED` |
| `history_frame` with a budget of 2 qubits, which forgets the five released ones | `PROGRAM_BUDGET` |

The general statement is in [`LifetimeFraming.lean`](../../QParamSpecSys/Execution/LifetimeFraming.lean): a run
of the gadget that is accepted alone is accepted beside disjoint qubits of a caller (`run_framed`), and the peak
is at most the larger of the earlier peak and the sum of the two (`peak_bound_with_history`). No Lean module
reads the five listings.
