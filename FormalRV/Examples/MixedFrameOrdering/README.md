# MixedFrameOrdering: source order and time order

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The lines of a listing need not be in the order of their times. In `fast.sysprog` a conditional Pauli frame at 1,000 ns
is written before a route at 0 ns:

```
program[data: 4, ancilla: 0, c: 1, syndrome: 0]:
  @0 ns  measure  basis=Z  data[0]  -> c[0]
  @400 ns  c[0] -> decode_syndrome  rounds=1
  @1000 ns  c[0] -> pauli_frame_update  Y data[1]
  @0 ns  route  data[2], data[3]
  for 0 <= i < 2 every 70 ns:
    @500 ns  H  data[2]
  @640 ns  CNOT  data[2], data[3]
  @790 ns  pauli_frame_update  Z data[3]
```

Two chains run beside each other on different qubits: measurement, decoder and conditional `Y`; and route, two `H`,
`CNOT` and `Z`. The first chain ends last. The listings are written by hand, not compiled.

| Quantity | `slow` | `fast` |
|---|---:|---:|
| Measurement | 700 ns | 400 ns |
| Decoder | 1,100 ns | 600 ns |
| Frame update | 500 ns | 250 ns |
| Route of two qubits | 900 ns | 500 ns |
| One-qubit gate | 130 ns | 70 ns |
| `CNOT` | 270 ns | 150 ns |
| Classical bandwidth, 1 bit per frame update | 2 bits/us | 4 bits/us |
| Routing bandwidth, 2 qubits per route | 3 qubits/us | 4 qubits/us |
| End of measurement and decoder | 1,800 ns | 1,000 ns |
| End of the second chain | 1,930 ns | 1,040 ns |
| Completion | 2,300 ns | 1,250 ns |
| Peak qubits | 4 | 4 |

`sparse_slow.sysprog` and `sparse_fast.sysprog` are the same programs with one billion ancilla names declared and none
allocated. Their resources are the same: a declared name is not a qubit.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_mixed_frame_ordering
```

The resource VM validates the four listings with the completions and peaks above. It reports one `gate_without_route`,
the `CNOT`, because the two `H` stand between it and its route. The changes of
`ftq_vm/ocaml/test/cases/mixed_frame_ordering.cases` lower one capacity or lengthen one duration of the machine at a
time, and each is refused. Two others are validated: without the route, and without the decoder call, which is counted
under `read_before_decode`. The Python VM, a test oracle, refuses these two (`ROUTE_REQUIRED`, `DECODE_REQUIRED`).

The Python test also simulates the states. On all 16 basis inputs and one entangled input, for both measurement results,
the operations in source order and in time order give the same state as the calculation by hand, in which the two `H`
cancel. If the conditional `Y` is moved before the measurement, the state differs.

No Lean module checks the files of this folder.
