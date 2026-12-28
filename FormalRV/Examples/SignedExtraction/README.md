# SignedExtraction: stabilizers with Y factors and signs

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

The example compiles syndrome extraction for codes whose stabilizers mix X and Z, contain Y or have a minus sign. Each
check uses one ancilla in `|+⟩`, controlled gates onto the data and an X measurement of the ancilla. A minus sign adds a
`Z` on the ancilla. The round of `yy_negative`, for the stabilizer `-Y[0]Y[1]`:

```
gadget surfaceRound[data: dbase + 2, ancilla: abase + 1, c: 0, syndrome: cbase + 1](dbase, abase, cbase) spans 2840 ns:
  @0 ns  request_ancilla  count=1  ancilla[abase]
  @1100 ns  H  ancilla[abase]
  @1190 ns  Z  ancilla[abase]
  @1280 ns  route  ancilla[abase], data[dbase:dbase + 1]
  @1880 ns  CY  ancilla[abase], data[dbase]
  @2010 ns  CY  ancilla[abase], data[dbase + 1]
  @2140 ns  measure  basis=X  ancilla[abase]  -> syndrome[cbase]
  @2840 ns  release_ancilla  count=1  ancilla[abase]
```

| Listing | Code | Rounds | Completion | Peak qubits |
|---|---|---:|---:|---:|
| `yy` | Two qubits, stabilizer `YY` | 1 | 3,950 ns | 3 |
| `yy_negative` | Two qubits, stabilizer `-YY` | 3 | 10,720 ns | 3 |
| `five` | Five-qubit code, four mixed X/Z stabilizers | 1 | 12,340 ns | 6 |
| `five_negative` | The same, first stabilizer negated | 2 | 23,360 ns | 6 |
| `five_transfer` | `five_negative` on a machine with 2 classical bits/us | 2 | 27,360 ns | 6 |

A check of weight `w` takes preparation + 90 + 600 + 130 × `w` + 700 ns, and 90 ns more with a minus sign. The checks
run one after the other, then the decoder runs once.

- Preparation takes 800 ns and decoding 1,500 ns; in `yy_negative` 1,100 ns and 2,200 ns.
- `five`: 4 × (800 + 90 + 600 + 520 + 700) + 1,500 = 12,340 ns.
- `five_transfer`: sending 8 syndrome bits at 2 bits/us takes 4,000 ns more than in `five_negative`. The listing says
  so: `decode_syndrome  rounds=2  input_ns=4000 ns`.

## What Lean proves

`five`, `five_negative`, `five_transfer` and `yy` each have a module that certifies the listing and compares its peak
and completion with the table (`hand_observation`). It also checks the compiled operations against the code:

| Theorem | Statement |
|---|---|
| `source_checked` | The operations measure exactly the signed stabilizers of the code, in every round, before decoding |
| `quantum_branch` | For every list of outcomes and every state, the circuit acts as these ideal measurements |
| `storage_checked` | The allocated ancillas and the written records are those of the `.qec` program |

The general theorems are `checked_branch` in [`SignedExtraction.lean`](../../Compile/Extraction/SignedExtraction.lean),
those of [`ExtractionStorage.lean`](../../Compile/Extraction/ExtractionStorage.lean), and `source_measurements` in
[`ExtractionMeasurementCount.lean`](../../Compile/Extraction/ExtractionMeasurementCount.lean): an accepted circuit has
`rounds × stabilizers` measurements. They hold for every circuit that the check accepts, not for every output of the
compiler, and they describe ideal gates: they are no proof of fault tolerance.

[`Controls.lean`](Controls.lean) proves that the check refuses a circuit without the sign gate, with `CNOT` in place of
`CY`, without preparation, `H`, measurements or decoder, with a decoder that starts too early, or with half of the
rounds. [`five_transfer.lean`](five_transfer.lean) refuses a transfer of 3,000 or 0 ns, a missing record and a wrong
number of rounds. The files `*Source.lean` hold the codes as data. `yy_negative` has no Lean module.

## Check this example

From the repository root:

```sh
lake build FormalRV.Examples.SignedExtraction.Controls FormalRV.Examples.SignedExtraction.five_transfer
dune runtest --root ftq_vm/ocaml
python3 -m unittest ftq_vm.test_maintenance_quantum
```

`ftq_vm/ocaml/test/cases/signed_extraction.cases` lowers each capacity that `five` uses, raises each of its latencies,
and removes the machine; the resource VM refuses all of them. It validates `five_negative` without its sign gate: the
circuit is wrong, but its resources are not. The Python test runs the gates of the first four listings on code states
and finds the wrong syndrome when the sign gate is missing. `five_transfer` is checked by Lean only.

To write the files again, use a scratch folder:

```sh
mkdir -p compiler/_scratch/signed
(cd compiler && dune exec test/signed_extraction.exe -- _scratch/signed)
```
