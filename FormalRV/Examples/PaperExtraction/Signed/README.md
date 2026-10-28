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

| Fixture | Peak | Completion |
|---|---:|---:|
| `one` | 10 qubits | 25,750 ns |
| `two` | 10 qubits | 41,500 ns |

No Lean module checks the files of this folder.

Recheck from the repository root:

```powershell
python3 -m unittest ftq_vm.test_current_paper_extraction
```
