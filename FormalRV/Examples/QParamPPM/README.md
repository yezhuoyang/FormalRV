# QParamPPM: four measurement programs compiled to a machine schedule

[Examples](../README.md) · [Language of `.qppm`](../../QParamPPM/README.md) ·
[Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

Each example is a small program of Pauli-product measurements (`.qppm`), its version on surface-code blocks of
distance 3 (`.qec`), a test machine (`.machine`) and the scheduled listing (`.sysprog`). The compiler tests
and some Lean modules read these files.

| Program | What it does | Values of the parameters in the listing |
|---|---|---|
| `ZZmerge` | measures `Z[a] Z[b]` and corrects qubit `b` | `a = 0`, `b = 1` |
| `LoopMerge` | the same on `n` pairs of qubits, in a loop | `n = 1`, `base = 0` |
| `GadgetLoop` | the program of `LoopMerge` with the loop body as a gadget `zzm` | `n = 1`, `base = 0` |
| `DJ` | measures `n` qubits in `Z` and corrects each | `n = 1`, `rec = 0` |

`ZZmerge.qppm`:

```
program[q: 2, c: 1]:
  measure Z q[a] Z q[b] -> c[0]
  when c[0]:
    frame X q[b]

spec program:
  requires  a < b
  resource  { meas: 1, correct: 1, magicT: 0, magicCCZ: 0, stmts: 3 }
```

In `ZZmerge.qec` the measurement is a merge of two blocks with one ancilla and six check qubits, three rounds
of extraction, two decodings and a split. The `X` correction on block `b` depends on two of the decoded bits.

## The machine

The four `.machine` files have the same values. They are assumptions for a test, not values from the
literature.

| Capacity | Value | Latency | Value |
|---|---:|---|---:|
| Qubits | 9739 | One-qubit gate | 25 ns |
| Factories | 1 | Two-qubit gate | 50 ns |
| Parallel gates | 1 | Measurement | 550 ns |
| Decoders | 5 | Preparation of an ancilla | 250 ns |
| Classical bandwidth | 128 bits/us | Route | 1,000 ns |
| Routing bandwidth | 16 qubits/us | Decoding | 10,000 ns |
| Ancilla bandwidth | 64 qubits/us | Magic state | 135,000 ns |
| | | Frame update | 25 ns |

The frame update sets the classical bandwidth. It reads two bits in 25 ns, which is `2·1000/25 = 80` bits/us,
so 64 bits/us are not enough. No program here requests a magic state. The listings state no budget for the
program or the gadgets.

## Check this example

From the repository root, with the OCaml environment of the [compiler guide](../../../compiler/README.md):

```sh
(cd compiler && dune exec test/export/qec_corpus.exe -- ../FormalRV/Examples \
    --manifest ../FormalRV/Examples/CORPUS_MANIFEST.tsv --check)
lake build FormalRV.QParamSpecPPM.Pins.Pins
```

The first command compiles the sources registered in [CORPUS_MANIFEST.tsv](../CORPUS_MANIFEST.tsv), among them
these four. The second checks `ZZmerge.qppm` and `GadgetLoop.qppm` in Lean:
[Pins.lean](../../QParamSpecPPM/Pins/Pins.lean) reads the files, proves that the program of `ZZmerge` has the
shape written above (`zzMerge_shape`), and compares the `resource` lines with the counts of the lowered
programs. A wrong line fails the check.
