# ExtractionSequence: rounds of extraction and the decoder

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

A round of extraction measures every check of a code once. The rounds on one block follow each other, because
each call holds the whole block. A decoder can work on an earlier round at the same time, if the machine has a
free decoder and enough classical bandwidth. This example shows when it does.

## One round by hand

The five-qubit code has four checks of weight four. For each check, the gadget resets one ancilla, applies `H`,
routes, applies four two-qubit gates and measures. With the machine of the first table:

```
4×400 + 4×30 + 4×1100 + 16×75 + 4×600 = 9,720 ns
```

Five data qubits and one ancilla give a peak of six qubits.

## Three regions

`three.qec` and `traffic.qec` are the same program, with 1, 2 and 1 rounds:

```
extract LogicData[0][0] rounds=1 using ancilla[0,4) -> syndrome[0,4)
decode rounds=1 syndrome[0,4)
extract LogicData[0][0] rounds=2 using ancilla[4,12) -> syndrome[4,12)
decode rounds=2 syndrome[4,12)
extract LogicData[0][0] rounds=1 using ancilla[12,16) -> syndrome[12,16)
decode rounds=1 syndrome[12,16)
```

The machines differ only in the classical bandwidth. Both have one decoder, and a decode takes 13,000 ns.

| Output | Classical bandwidth | Decodes start | Peak | Completion |
| --- | --- | --- | --- | --- |
| `three.sysprog` | 2 bits/us | 38,880, 51,880, 64,880 ns | 6 qubits | 77,880 ns |
| `traffic.sysprog` | 3 bits/us | 9,720, 29,160, 42,160 ns | 6 qubits | 55,160 ns |

An extraction call reserves 2 bits/us and a decode 1 bit/us. With 2 bits/us they cannot overlap, so the decodes
start after the fourth round: 4 × 9,720 + 3 × 13,000 = 77,880 ns. With 3 bits/us each decode starts when its
last round is ready and the decoder is free. The last one ends at 42,160 + 13,000 = 55,160 ns. Both programs
state 77,880 ns as their time budget.

## Nested loops

The `nested` programs run one round and one decode in each step of two loops, `2 <= i < 4` and `3 <= j < 5`. The
ancilla and syndrome bands of a step start at `checks * (2*(i-2) + (j-3))`, so the four steps use different
records.

| Output | Code | One round | Decoders | Classical bandwidth | Peak | Completion | Time budget |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `nested.sysprog` | Five-qubit | 9,720 ns | 1 | 2 bits/us | 6 qubits | 90,880 ns | 90,880 ns |
| `nested-wide.sysprog` | Five-qubit | 12,880 ns | 2 | 4 bits/us | 6 qubits | 71,520 ns | 131,520 ns |
| `nested-steane.sysprog` | Steane | 19,140 ns | 2 | 4 bits/us | 8 qubits | 96,560 ns | 156,560 ns |

`nested` uses the first machine: 4 × 9,720 + 4 × 13,000 = 90,880 ns. The other two use a machine with reset 500
ns, one-qubit gates 60 ns, two-qubit gates 90 ns, measurement 800 ns, routing 1,500 ns and decoding 20,000 ns, a
routing bandwidth of 4 qubits/us and an ancilla bandwidth of 2 qubits/us:

```
five-qubit code:  4×500 + 4×60 + 16×90 + 4×1500 + 4×800 = 12,880 ns
Steane code:      6×500 + 3×60 + 24×90 + 6×1500 + 6×800 = 19,140 ns
```

Steane has six checks of weight four, and only its three X checks need an `H`. Each decode starts when its round
ends, so the total is four rounds and one decode: 4 × 12,880 + 20,000 = 71,520 ns and 4 × 19,140 + 20,000 =
96,560 ns. A decode is longer than a round, so two decodes and an extraction overlap and reserve 1 + 1 + 2 = 4
bits/us.

No schedule is claimed to be the shortest.

## Check

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

- [`extraction_sequence.cases`](../../../ftq_vm/ocaml/test/cases/extraction_sequence.cases) and
  [`extraction_loops.cases`](../../../ftq_vm/ocaml/test/cases/extraction_loops.cases) validate the five
  listings. They refuse fewer qubits, gate slots, decoders or bandwidth (`CAPACITY_NOT_ADMITTED`) and longer
  operations (`QUBIT_BUSY`, once `CAPACITY_NOT_ADMITTED`).
- A decode that reads a syndrome band before it is written passes the resource VM, which only counts it in
  `protocol_findings`. The Python VM refuses it (`RECORD_NOT_READY`). Such rules are listed in
  [VM_RULES_PYTHON_ONLY_2026-10-11.md](../../../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).

To compile the programs, give a machine file and the base name of the output:

```sh
cd compiler
mkdir -p _scratch/extraction
dune exec tools/extraction_sequence.exe -- ../FormalRV/Examples/ExtractionSequence/traffic.machine _scratch/extraction/traffic
dune exec tools/extraction_loops.exe -- ../FormalRV/Examples/ExtractionSequence/nested-steane-input.machine \
  _scratch/extraction/nested-steane --steane
```

The current compiler keeps the rounds in loops and does not overlap them with the decodes. Its versions of
`traffic`, `nested-wide` and `nested-steane` therefore take their whole time budget, longer than the stored
listings. `three` and `nested` keep the times of the tables.
