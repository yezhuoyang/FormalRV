# SplitBinding: a split must name its merge

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

A lattice-surgery measurement in `.qec` joins patches in a named merge and separates them with a split. The
example measures the logical Z of a two-qubit code with the stabilizer `ZZ`. From `split1000.qec`:

```
  alloc ancilla[0,1)
  prepare |+> -> ancilla[0,1)
  alloc ancilla[1,3)
  ZZMerge Seam = merge Z[LogicData[0][0]] with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved
  extract Seam[0][0] rounds=1 using ancilla[3,4) -> syndrome[0,1)
  decode rounds=1 syndrome[0,1)
  decode rounds=1 c[0,2)
  Z[LogicData[0][0]] = split Seam
```

[`qec_split_binding.ml`](../../../compiler/lib/qec_admission/qec_split_binding.ml) requires that the split
names the active merge and returns exactly its operands. `split Other`, a different operand or a second split
is refused. The listing could not show the mistake, since it contains only physical qubits.

## Three machines

| Listing | Preparation `R` | Decoder latency `L` | Decoders | Completion | Peak qubits |
|---|---:|---:|---:|---:|---:|
| `split1000` | 1,000 ns | 2,000 ns | 1 | 7,700 ns | 5 |
| `split2000` | 2,000 ns | 5,000 ns | 2 | 12,700 ns | 5 |
| `split_serial_decoder` | 2,000 ns | 5,000 ns | 1 | 14,300 ns | 5 |

The peak is the two data qubits and three ancillas, prepared together at the start. The times follow from `R`
and `L`:

| Time | Event |
|---:|---|
| `R` to `R+1,100` | Two `H`, a route of 500 ns, then `CZ` and `CNOT` of the first check, 200 ns each |
| `R+1,100` to `R+1,800` | Route and `CNOT` of the second check |
| `R+1,800` to `R+2,300` | The last two measurements, together at 4 bits/us; then the ancillas are released |
| `R+2,300` | The decoding of `c[0:1]` starts, and the syndrome extraction, which takes `R+1,400` |
| `2R+3,700` | The syndrome is ready for its decoding |

With two decoders the syndrome decoding starts at once and ends at `2R+3,700+L`: 12,700 ns. With one decoder
it also waits for the first decoding, which ends at `R+2,300+L`. That changes nothing in `split1000`, but
costs 1,600 ns in `split_serial_decoder`: 9,300 + 5,000 = 14,300 ns. The contract allows 5 qubits and 30,000
ns.

Each listing has the `.qec`, `.machine` and `.sysspec` it was compiled with beside it.

## Check this example

From the repository root:

```sh
(cd compiler && dune build @test/runtest-split_binding)
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_split_binding ftq_vm.test_channel_schedule
```

The compiler test refuses splits with a wrong name, changed, missing or repeated operands, and a second split.
`ftq_vm/ocaml/test/cases/split_binding.cases` refuses `split2000` on a machine with one decoder, 4 qubits, 5
routed qubits/us or 3 classical bits/us (`CAPACITY_NOT_ADMITTED`). It validates `split1000` with a `CNOT` in
place of the `CZ`: the resources are the same, the circuit is wrong.

The Python tests find that error. `test_split_binding` runs the scheduled gates on the encoded state (|00⟩|0⟩
+ |11⟩|1⟩)/√2, whose last qubit is an untouched reference, and compares the state for each result with that of
an ideal logical Z measurement.

`test_channel_schedule` checks the order of the instructions. The compiler starts the second check before the
first ends, and it releases the ancillas before the syndrome extraction. The test compares states on a fixed
entangled input:

| Comparison | Result |
|---|---|
| The gates and measurements of the merge in the order of the checks and in the scheduled order, for each of the four pairs of outcomes, on all three machines | same state; the probabilities add up to 1 |
| The same with two gates exchanged that share a qubit | different state |
| The preparation of an ancilla before and after a `CNOT`, `CZ` or `CY` on other qubits | same state; on a shared qubit, different |
| The release of an ancilla before and after a measurement gadget on other qubits | same state for each outcome |

The states must be compared for each outcome. An average over the outcomes can hide a wrong exchange, and the
test contains an example. These are numerical checks on small states. No Lean module checks the files of this
folder.

To write the files again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/split
(cd compiler && dune exec test/split_binding.exe -- _scratch/split)
```
