# RecordScheduling: reordering around a measured record

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

Two instructions on different qubits can still depend on each other: a frame update reads a record that a measurement
writes. In the hand-written `fast.sysprog` the lines keep the order of the source, and the start times give the order of
execution:

```
program[data: 2, ancilla: 0, c: 1, syndrome: 1]:
  @0 ns  H  data[0]
  @0 ns  H  data[1]
  @100 ns  measure  basis=Z  data[0]  -> c[0]
  @500 ns  measure  basis=Z  data[1]  -> syndrome[0]
  @200 ns  c[0] -> decode_syndrome  rounds=1
  @400 ns  c[0] -> pauli_frame_update  X data[0]
  @600 ns  syndrome[0] -> decode_syndrome  rounds=1
```

Counted from 0, the lines run in the order 0, 1, 2, 4, 5, 3, 6. The second measurement moves behind the first decoding
and the frame update. It touches neither their qubit nor their record, so the result is the same.

| | `fast` | `slow` |
|---|---:|---:|
| Decoder latency | 200 ns | 700 ns |
| First decoding | 200–400 ns | 200–900 ns |
| Frame update | 400–500 ns | 900–1,000 ns |
| Second measurement | 500–600 ns | 1,000–1,100 ns |
| Second decoding, completion | 800 ns | 1,800 ns |

Both machines have 2 qubits, 2 gate slots, 1 decoder and 10 classical bits/us, and the program uses all of them: a
measurement sends 1 bit in 100 ns.

## Check this example

From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_record_schedule
```

`ftq_vm/ocaml/test/cases/record_schedule.cases` runs both listings and changed copies of `fast`:

| Change | Verdict |
|---|---|
| 9 bits/us, no decoder, or 1 gate slot | `CAPACITY_NOT_ADMITTED` |
| Frame update at 300 ns, before its record is decoded | `RECORD_UNDECODED` |
| Frame update controlled by `syndrome[0]` | validated, counted in `protocol_findings.read_before_decode` |
| Frame update with the unknown word `adaptive` | `OPERAND` |

The Python test compares the source order with the scheduled order on a state of the two data qubits and a third,
untouched qubit. For all four outcomes and all four initial records, the quantum branch and the final records agree, and
the probabilities add up to 1. A second test exchanges two operations on different qubits that share a control record:
the final records agree, but the quantum states differ. The Python VM also refuses the third change of the table.

No Lean module checks the files of this folder. The frame update is one conditional instruction;
[GuardedScheduling](../GuardedScheduling/README.md) covers guarded blocks.
