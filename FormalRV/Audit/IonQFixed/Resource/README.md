# IonQFixed: resources

[Paper guide](../README.md) · [Validation](Reports/Validation.md) · [IonQ resources](../../IonQ/Resource/README.md)

**Question.** What does the paper's circuit cost at a parameter point where its binary GCD is exact on
every input?

**Answer.** A point addition takes 2,084,340 Toffolis without its lookups, 72.6 % more than at the
paper's point. The program takes 65,046,079 Toffolis (+60.7 %) on 1,822 logical qubits (+21.0 %). Runtime
and physical qubits are not established at either point: the program has no listing on the paper's
device.

## Toffoli count at secp256k1

Counted by the source interpreter (`compiler/analysis/ionq_source`, `--fixed`); every Toffoli of the
program is executed on every branch.

| Component | The paper's point | IonQFixed | Change |
|---|---:|---:|---:|
| Record of the binary GCD, and its inverse | 150,306 | 328,583 | +118.6 % |
| Replay (division or multiplication) | 272,252 | 354,222 | +30.1 % |
| In-place multiplication (record, replay, unrecord) | 572,864 | 1,011,388 | +76.5 % |
| Point addition without lookups | 1,207,292 | 2,084,340 | +72.6 % |
| Point addition (three lookups of `2^16` entries and the phase lookup) | 1,436,664 | 2,313,712 | +61.0 % |
| 28 point additions and the first lookup of `2^18` entries | 40,488,735 | 65,046,079 | +60.7 % |
| Logical qubits | 1,506 | 1,822 | +21.0 % |

Where the cost comes from:
- The record's comparisons read 258 bits instead of the top 77, at each of its 513 steps instead of 402.
- Its registers shrink only from step 258 on, at the paper's rate, instead of from the start.
- Both replays run 513 steps instead of 402.
- The two shared registers hold the record's values at full width with its stored flags beside them:
  504 qubits each instead of 346.

The other operations of the point addition are unchanged.

The in-place multiplication's figure is the record, one replay and the inverse record. The point addition
has two of them, and its lookups and the rest of its arithmetic are as at the paper's point.

## What is not checked, and why

- Layers, runtime and footprint of a compiled program: there is no `.qec` or `.sysprog` stage of the
  program at either point. Logical qubits and Toffolis are what this point changes; the device stage is
  the IonQ audit's.
- The fault budget `Λ`: a premise at both points (`Semantic/Compilation/MeanSuccess`).
