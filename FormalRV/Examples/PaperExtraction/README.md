# PaperExtraction: one and two extraction rounds of a small surface code

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

Syndrome extraction of one surface `[[9,1,3]]` block, compiled from `.qec`, small enough to add up by hand. The code
and the machines are test inputs: they are not those of an audited paper, whose programs are in
[`FormalRV/Audit`](../../Audit/README.md).

`two.qec` and its compiled `main`:

```
extract LogicData[0][0] rounds=2 using ancilla[0,16) -> syndrome[0,16)
decode rounds=2 syndrome[0,16)
```

```
@0 ns  call surfaceRound(0, 0, 0)
@15700 ns  call surfaceRound(0, 8, 8)
@31400 ns  syndrome[0:15] -> decode_syndrome  rounds=2
```

A round measures four X checks and four Z checks, two of weight 2 and two of weight 4 in each basis, one after the
other. That is 24 two-qubit gates:

`8*reset + 4*gate1q + 24*gate2q + 8*route + 8*measure` = 2,000 + 100 + 1,200 + 8,000 + 4,400 = 15,700 ns.

The decoder adds 10,000 ns once, after all rounds. Nine data qubits and one live ancilla give a peak of 10; the eight
ancilla names of a round are used one after the other.

| Listing | What differs | Peak qubits | Completion |
|---|---|---:|---:|
| `one` | One round | 10 | 25,700 ns |
| `two` | Two rounds | 10 | 41,400 ns |
| `borrowed` | Two rounds on nine ancillas prepared for them, 250 ns before, and released at the end | 10 | 41,650 ns |
| `Slow/one` | A slower machine, one round | 10 | 44,820 ns |
| `Slow/two` | A slower machine, two rounds | 10 | 72,640 ns |
| `Signed/one` | One check has a negative sign, one round | 10 | 25,750 ns |
| `Signed/two` | The same, two rounds | 10 | 41,500 ns |

- `Slow`: reset 500, one-qubit gate 35, two-qubit gate 70, route 2,000, measurement 750 and decoder 17,000 ns. A round
  takes 27,820 ns. A round reserves 3 qubits/us of routing and 2 qubits/us of preparation, in place of 5 and 4; the
  classical rate stays 2 bits/us, because rates are rounded up.
- [`Signed`](Signed/README.md): the sign costs two gates of 25 ns per round and changes what a record means.
- `borrowed.sysprog` is a caller written by hand around the compiled gadgets `surfaceRoundLogicalAncilla` of `two`.
  Preparing nine physical qubits does not prepare a logical state.

No listing uses a factory.

## Check this example

From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/PaperExtraction/two.sysprog --json --validate-resources
python3 -m unittest ftq_vm.test_current_paper_extraction
```

The resource VM validates the seven listings with the numbers of the table; no case of `ftq_vm/ocaml/test/cases/` reads
them. The Python test runs them in the Python VM, a test oracle, and refuses changed listings: each capacity one too
small, an ancilla name used twice, a private ancilla that is also a borrowed one, and a decoder call 1 ns early.
`scripts/vm_audits/audit_current_paper_extraction.py` writes `borrowed.sysprog` and the results of that run,
`VM_AUDIT.json`, into this folder.

[`compiler/tools/paper_extraction.ml`](../../../compiler/tools/paper_extraction.ml) writes the `.qec`, `.machine`,
`.sysspec` and `.sysprog` files of `one` and `two`, given a machine file and an output folder:

```sh
mkdir -p compiler/_scratch/paper-extraction
(cd compiler && dune exec tools/paper_extraction.exe -- ../FormalRV/Examples/PaperExtraction/one.machine _scratch/paper-extraction)
```

`--negative-z` adds the sign of `Signed`. No Lean module checks the files of this folder.
