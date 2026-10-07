# A sign changes the measurement, not just the notation

[Examples guide](../../README.md) · [Compiler](../../../../compiler/README.md) · [VM and syscalls](../../../../ftq_vm/README.md)

These local Surface [[9,1,3]] fixtures declare a negative Z stabilizer and use the
actual QEC-to-SysProg compiler. They are small extraction examples, not a paper's
full program or fault-tolerance proof.

For a Pauli word $`P`$, measuring the signed check $`-P`$ has branch projector

```math
M_b=\frac{I+(-1)^b(-P)}2=\frac{I-(-1)^bP}2.
```

Dropping the sign exchanges the meaning of the recorded outcomes. The emitted
H/Z preparation, CZ ladder, and X measurement realize the signed-check grammar.
Removing its sign-preparation Z gate can still pass resource admission: legal
times and ownership do not imply the right observable.

## Cost and evidence

The signed round costs 15,750 ns; decoding adds 10,000 ns. Fresh scratch is
released after each check, so the physical peak is nine data qubits plus one
scratch qubit.

| Fixture | Peak | Completion | Current proof source |
|---|---:|---:|---|
| `one` | 10 qubits | 25,750 ns | [One.lean](One.lean) |
| `two` | 10 qubits | 41,500 ns | [Automatic.lean](Automatic.lean) |

The one-round proof binds the actual source/code, complete emitted circuit,
decoder, storage history, machine fields, and resource certificate. It rejects
the circuit with the sign gate removed. The two-round proof producer consumes
four concrete inputs—QEC source, machine, specification, and SysProg—and constructs
the corresponding source-linked certificate. Parser/import correctness remains
part of the trust boundary; generated data do not by themselves prove a parser.

Recheck from the repository root:

```powershell
lake build FormalRV.Examples.PaperExtraction.Signed.One FormalRV.Examples.PaperExtraction.Signed.Automatic
python -m unittest ftq_vm.test_current_paper_extraction
```

The former `InputControls.lean` is no longer present; old build counts mentioning
it are not current evidence. [Composition](../Composition.lean) explains the
separate local-region composition. Extending this result to arbitrary lowering
branches, calls, loops, guards, factories, and maintenance requires their semantic,
resource, and identity obligations for the same source/output pair.
