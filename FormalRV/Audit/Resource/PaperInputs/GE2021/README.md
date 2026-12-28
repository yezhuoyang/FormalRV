# GE2021: component inputs

[Paper guide](../../../GidneyEkera2021/README.md) · [Resource findings](../../../GidneyEkera2021/Resource/README.md) · [Machine catalog](../README.md)

Distance-27 parts of the Gidney–Ekerå program that are checked on their own. The listing of the whole program
and its verdict are in the paper guide.

| Path | Contents |
|---|---|
| [`program.qec`](program.qec) | The compiled program that the [round](../../../../Examples/GE2021Round/README.md) and [masked phase](../../../../Examples/GE2021Masked/README.md) examples take their code and gadgets from |
| [`ResourceScale`](ResourceScale/README.md) | The readout component at the register width of RSA-2048 |

## Example: prepare a block without exceeding bandwidth

One distance-27 block needs 729 physical qubits. The [component machine](../components/GE2021Surface27/input.machine)
allows 20 prepared qubits per µs and a reset of 400 ns. One request for all 729 would exceed that rate, so the
allocation is divided into batches:

```math
b=\left\lfloor20\cdot\frac{400}{1000}\right\rfloor=8,\qquad
k=\left\lceil\frac{729}{8}\right\rceil=92,\qquad
T=k\cdot400=36{,}800\ \mathrm{ns}.
```

There are 91 batches of eight qubits and one last qubit. The
[allocation example](../../../../Examples/AncillaPreparation/README.md) records this schedule. It covers the
physical allocation only; the preparation of an encoded state needs its own circuit.

| Example | Subject |
|---|---|
| [Encoded preparation](../../../../Examples/GE2021Preparation/README.md) | The encoded state after the allocation |
| [Shared preparation](../../../../Examples/GE2021PreparationShared/README.md) | The same extraction round used by several callers |
| [Distance-27 round](../../../../Examples/GE2021Round/README.md) | The extraction gadget |
| [Readout](../../../../Examples/GE2021Readout/README.md) | Extraction, decoding and logical readout |
