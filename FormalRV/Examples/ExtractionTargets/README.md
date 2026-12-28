# ExtractionTargets: extraction on a block that holds no data

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

An extraction must measure the block that the source names. This program has no data at all. It allocates one
encoded ancilla block of the code with the single check `Y[0]Y[1]`, extracts the check and decodes it:

```
program[LogicData: 0, c: 1, ancilla: 1] (YY[0] LogicData, YY[1] LogicalAncilla):
  alloc LogicalAncilla[0,1)
  extract LogicalAncilla[0][0] rounds=1 using ancilla[0,1) -> syndrome[0,1)
  decode rounds=1 syndrome[0,1)
```

The listing must therefore call the version of the gadget that works on ancilla qubits, and declare `data: 0`:

```
@0 ns  request_ancilla  count=2  ancilla[0:1]
@1000 ns  call surfaceRoundLogicalAncilla(0, 2, 0)
@3500 ns  release_ancilla  count=2  ancilla[0:1]
@3500 ns  syndrome[0] -> decode_syndrome  rounds=1
```

[`Qec_extraction_targets.resolve`](../../../compiler/lib/qec_admission/qec_extraction_targets.ml) finds the
blocks: the explicit list if the instruction has one, else the register that it names, else the active merge of
that name. A name that fits none of these is an error. The compiler uses the same blocks to decide which others
are idle and need their own round.

## The times by hand

| Quantity | `ancilla1000` | `ancilla2000` |
|---|---:|---:|
| Ancilla preparation | 1,000 ns | 2,000 ns |
| Ancilla bandwidth | 2 qubits/us | 1 qubit/us |
| Decoder latency | 2,000 ns | 4,000 ns |
| One extraction | 2,500 ns | 3,500 ns |
| Completion | 5,500 ns | 9,500 ns |
| Peak | 3 qubits | 3 qubits |

An extraction prepares one more ancilla, applies `H` (100 ns), routes three qubits (500 ns), applies two `CY`
gates (200 ns each) and measures (500 ns): preparation + 1,500 ns. The program prepares the block, extracts and
decodes, so it takes `2 × preparation + 1,500 + decoder` ns. The two qubits of the block and the ancilla of the
extraction make the peak of three. The preparation of the block uses the whole ancilla bandwidth, and the route
needs 3 qubits in 500 ns, which is 6 qubits/us.

## Check

From the repository root:

```sh
python3 -m unittest ftq_vm.test_extraction_targets
dune runtest --root ftq_vm/ocaml
cd compiler
mkdir -p _scratch/targets
dune exec test/extraction_targets.exe -- _scratch/targets
```

- [`test_extraction_targets.py`](../../../ftq_vm/test_extraction_targets.py) simulates the listings on the four
  basis states and on a superposition, and compares the result with the projector of `YY`. It also refuses 13
  changes to the machine or the program.
- [`extraction_targets.cases`](../../../ftq_vm/ocaml/test/cases/extraction_targets.cases) gives the same
  verdicts with the resource VM: `CAPACITY_NOT_ADMITTED`, `QUBIT_BUSY` and `PROGRAM_BUDGET` for the machine,
  `REGISTER_BOUNDS` for a call on the data register. A listing with `CNOT` in place of `CY` measures the wrong
  operator and still passes: a resource check says nothing about the quantum operation.
- [`extraction_targets.ml`](../../../compiler/test/extraction_targets.ml) tests the choice of blocks and
  compiles both programs into the scratch folder. The current compiler writes the round as a loop of one step,
  with the same times and peak.

[Source.lean](Source.lean) holds the compiler's input as Lean data, including a field that `.qec` text does not
show (`eparents = none`). It states no theorem.
