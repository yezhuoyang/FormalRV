# CainXuFixedFixCode: the serial listing of the whole program

[Resource findings](../README.md) · [Guide](../../README.md) · [Inputs](../Inputs/README.md) · [The baseline's listing](../../../CainXu2026/Resource/System/README.md)

The whole Cain–Xu program on LP24, lowered one measurement after another as the baseline is, with one
difference: the code's logical rows are the canonical basis. Machine, contracts, parameter point, lowering
options, compile options and VM are the baseline's. The difference of the two verdicts is therefore the cost of
the baseline's heavy logical representatives.

## The stages

| Stage | Gadgets | md5 of the joined text (LF) | Made by |
|---|---|---|---|
| `CainXuFixedFixCode.prog/` | 63, through the `use` | `8701fd6aa3eedc4e2a9e673af614d153` | authored: one line |
| `CainXuFixedFixCode.qppm/` | 63 | `fe4056ef881c3e63d5d2e3d7c235ca2d` (the baseline's) | `prepare_mapped_qppm --ccx-open` |
| `CainXuFixedFixCode.qec/` | 73 | `d87ceed35ee12e6d1649f63c37731b38` (3,837,491 bytes; the baseline's is 17.8 MB) | `prepare_qec --code LP24c --distance 24`, the baseline's twelve options |
| `CainXuFixedFixCode.sysprog/` | 87 and `program` | `5d82bb653f7607aff6296cf902982a95` (130,854,696 bytes, 1,332,213 lines; the baseline's is 721 MB) | the staged compiler |

`reproduce.sh OUT stages` and `reproduce.sh OUT listing` run the commands and compare each result with the
installed stage.

## How the listing is compiled

The baseline's command with its own options and environment
([its guide](../../../CainXu2026/Resource/System/README.md#how-the-listing-is-compiled)), `call-ranges` and
`distance-loops` included: 371 s, 8.0 GB (the baseline: 909 s). The inverse transform's loop is cut at the
baseline's ten wires (1, 30, 31, 1476, 1506, 2026, 2056, 2057, 2956, 2986), since the layout of wires on blocks
is the same.

## The VM's verdict at the paper point

The resource VM of this tree (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`), run as for the baseline:
`--json --validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, by the program's 18 pieces (statements 1 to 5, 7, 8 and the eleven
statements of `cxIQFT`). The runtime bound a piece reports is the program's time at the end of its top-level
statement.

**Every piece is `RESOURCE_VALIDATED`, with no gadget contract inferred and no record rewritten before it is
read.**

| Quantity | Value |
|---|---|
| Runtime bound (the last statement's) | 31,994,620,134,287,322,000 ns (370,308 days, 1,013.9 years) |
| Peak qubits | 403,776 (in the exponentiation); 211,120 of them data qubits in 40 LP24 blocks |
| Largest reservations over the pieces | 150,696 concurrent gates, 58 decoders, 1 factory, 175,844 bits/µs of classical data, 27,300 qubits/µs of routing, 175,812 qubits/µs of ancilla bandwidth |
| VM time | 4,905 cpu-seconds |

| Piece | What | Runtime bound at its end (ns) | Peak qubits | VM cpu (s) |
|---|---|---:|---:|---:|
| 1 | first coset preparation | 13,633,414,687,872,000 | 400,052 | 166 |
| 2 | second coset preparation | 27,266,829,375,744,000 | 400,052 | 176 |
| 3 | Hadamards | 27,267,866,986,955,000 | 381,355 | 92 |
| 4 | `X(ctrlWire)` | 27,267,866,986,956,000 | 364,000 | 2 |
| 5 | the modular exponentiation `cxModExp` | 31,981,598,287,809,612,000 | 403,776 | 858 |
| 6.1 | `cxIQFT` statement 1, wires [0, 1) | 31,994,619,219,033,235,000 | 381,355 | 119 |
| 6.2 | `cxIQFT` statement 2, wires [1, 30) | 31,994,619,219,033,235,000 | 381,355 | 181 |
| 6.3 | `cxIQFT` statement 3, wires [30, 31) | 31,994,619,219,033,235,000 | 381,355 | 103 |
| 6.4 | `cxIQFT` statement 4, wires [31, 1476) | 31,994,619,219,033,235,000 | 381,355 | 231 |
| 6.5 | `cxIQFT` statement 5, wires [1476, 1506) | 31,994,619,219,033,235,000 | 381,355 | 1414 |
| 6.6 | `cxIQFT` statement 6, wires [1506, 2026) | 31,994,619,219,033,235,000 | 381,355 | 105 |
| 6.7 | `cxIQFT` statement 7, wires [2026, 2056) | 31,994,619,219,033,235,000 | 381,355 | 123 |
| 6.8 | `cxIQFT` statement 8, wires [2056, 2057) | 31,994,619,219,033,235,000 | 381,355 | 65 |
| 6.9 | `cxIQFT` statement 9, wires [2057, 2956) | 31,994,619,219,033,235,000 | 381,355 | 130 |
| 6.10 | `cxIQFT` statement 10, wires [2956, 2986) | 31,994,619,219,033,235,000 | 381,355 | 950 |
| 6.11 | `cxIQFT` statement 11, wires [2986, nE) | 31,994,619,219,033,235,000 | 381,355 | 73 |
| 7 | the exponent measurement | 31,994,619,990,786,087,000 | 381,403 | 103 |
| 8 | the final measurement loop | 31,994,620,134,287,322,000 | 372,254 | 14 |

Receipts: [`Pieces/`](Pieces), one VM report per piece; each names the listing by md5 and the VM by source hash.

## Against the baseline

| | CainXu2026 (LP24, its declared basis) | This listing (LP24, canonical basis) | Ratio |
|---|---:|---:|---:|
| Runtime bound | 80,178,156,211,480,799,000 ns (2,541 years) | 31,994,620,134,287,322,000 ns (1,013.9 years) | 0.399 |
| Peak qubits | 400,371 | 403,776 | 1.009 |
| Blocks; data qubits | 40; 211,120 | 40; 211,120 | 1 |
| Listing | 721 MB | 131 MB | 0.18 |

The schedule is 2.5 times shorter on the same code, machine and program. A serial surgery measures a logical
operator through a ladder over its support, and a canonical representative has 120 to 126 sites where the
baseline's has 398 (`Z`) and 1,274 (`X`) on average ([the two bases](../Inputs/README.md#against-the-baselines-labels)).
It is still a serial schedule: one factory in use at a time, and a thousand years.
