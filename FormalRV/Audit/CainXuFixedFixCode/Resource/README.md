# CainXuFixedFixCode: resource findings

[Guide](../README.md) · [The code and its bases](Inputs/README.md) · [Surgery windows and the layer](Surgery/README.md) ·
[The serial listing](System/README.md) · [The baseline's findings](../../CainXu2026/Resource/README.md)

## Current evidence

| Milestone | State | Evidence |
|---|---|---|
| The criterion on the exact seed, the canonical representatives, the residual sector | done | [`Code/LP24c.report.json`](Code/LP24c.report.json), [Inputs](Inputs/README.md); `compiler/test/qec_admission/lp_canonical_tests.ml` |
| The relation to the baseline's labels | done | [`Code/relation.json`](Code/relation.json): same checks, a symplectic change of basis, not a relabelling |
| One parallel measurement gadget | done for a whole column; a two-block window is certified and compiled, without a VM verdict | 364 `Z` measurements in one window: 13,905,000 ns on 62,790 qubits (VM) ([Surgery](Surgery/README.md#single-windows)) |
| A parallel Toffoli layer of the program's arithmetic | done, with unthickened windows | 9 windows, statements and systems admitted, every emitted row simulated: 1,310,247,000 ns on 1,213,180 qubits against 14,206,020,000 ns on 45,152 serially (VM) ([Surgery](Surgery/README.md#the-toffoli-layer)) |
| A complete adder with windows | done at 8 bits, with unthickened windows | 51 windows of 31 shapes, statements and systems admitted, the same operations as the serial stage: 18,507,461,000 ns on 718,214 qubits against 69,874,880,000 ns on 45,152 serially (VM); the compiler's checks of the finished listing not run ([Surgery](Surgery/README.md#the-adder)) |
| The whole program, serial lowering on the canonical basis | done: listing installed, validated by the VM by its 18 pieces | [System](System/README.md): 1,013.9 years on 403,776 qubits |
| The whole program with windows | lowered on the canonical labels and compared with its serial stage; not certified | 1,829 windows of 400 shapes, residual labels idle by the pass's check; 121 of 121 gadgets with windows do their serial stage's operations; the certificate was stopped at 17 GB ([Surgery](Surgery/README.md#the-whole-program)) |

## The same logical baseline

| Program | Code and lowering | Runtime bound (ns) | Peak qubits | Evidence |
|---|---|---:|---:|---|
| Layer of 12 Toffolis | LP24, the baseline's basis, serial | 41,971,236,000 | 45,152 | VM, a cut compiled for this comparison; 12 times the baseline's Toffoli step |
| | LP24, canonical basis, serial | 14,206,020,000 | 45,152 | VM, [`Surgery/Layer`](Surgery/Layer) |
| | LP24, canonical basis, unthickened windows | 1,310,247,000 | 1,213,180 | VM, [`Surgery/Layer`](Surgery/Layer) |
| | [`[[468, 36, 20]]`](../../CainXuFixedSmallerCode/Resource/README.md), windows | 1,012,911,000 | 162,276 | VM; unthickened: 1,021,911,000 on 126,348 |
| 8-bit adder | LP24, the baseline's basis, serial | 215,479,454,000 | 45,152 | VM, a cut compiled for this comparison |
| | LP24, canonical basis, serial | 69,874,880,000 | 45,152 | VM, [`Surgery/Adder`](Surgery/Adder) |
| | LP24, canonical basis, unthickened windows | none | none | a certified stage without a listing |
| Whole program | LP24, the baseline's basis, serial | 80,178,156,211,480,799,000 | 400,371 | VM, 18 pieces |
| | LP24, canonical basis, serial | 31,994,620,134,287,322,000 | 403,776 | VM, 18 pieces, [`System/Pieces`](System/Pieces) |

## What the thickening costs on LP24

The paper proves a thickening of `gamma_A` layers for a code whose pivot block is invertible (4 for the smaller
code) and of `d / 2` for a monomial seed like LP24's, where only the least syndrome weight, 2, is known. At the
assumed distance that is 12 layers:

| Window | `[[468, 36, 20]]`, 4 layers, 5 copies | LP24, 12 layers, 2 copies |
|---|---|---|
| `Z` of every label on one column | 36 products: 432 vertex checks, 612 ancilla qubits, 216 flux checks | 364 products and 2 residual rows: 7,644 vertex checks, 10,283 ancilla qubits, 3,003 flux checks |
| its ancilla against the block | 1.3 times | 1.9 times |
| one product with a port block | 584 vertex checks, 1,034 ancilla qubits, 463 flux checks | 6,576 vertex checks, 12,604 ancilla qubits, 6,040 flux checks (and 4 residual rows) |
| a layer window: 12 products with 12 port blocks | 3,840 vertex checks, 6,864 ancilla qubits, 3,180 flux checks | 52,704 vertex checks, 101,016 ancilla qubits, 48,456 flux checks (and 32 residual rows) |
| ancilla qubits for each product of the layer window | 572 | 8,418 |

A window on LP24 is three times as deep as on the smaller code and each layer is larger, because a column's
classical code has 273 pivot coordinates against 72. A window that measures a whole column is cheap for each
product (28 ancilla qubits each); a window that measures a few products on a column pays for the whole column, and
the adder's layers are of that kind. The paper's own table for its monomial code
`LP^{3×5}_33` (thickened to 10 for `d <= 20`) shows the same price. A proof that LP24's skeleton is sound with a
better constant would shrink the windows; this study does not have one.

## First unresolved obligations

1. **A layout that leaves the residual labels idle**, and its proof for a lowered program. Without it no window
   can be used in the whole program: every column or row window measures two residual operators of its block.
   The cost is known: 1,456 of 1,480 labels a block, which at the paper point is still 40 blocks.
2. **The compile and the VM's walk of windows of this size.** A window of the layer has 150,846 rows a round
   in 13 slots. The staged compiler, which simulates every emitted row against its merged row, was stopped after
   47 minutes and 7.1 GB on the layer's nine windows. The single windows compile in one to three minutes, but
   the VM took 2,494 cpu-seconds for the column window, passed 17 GB on a second run, and was stopped at 9 GB on
   the two-block window. Until this is cheaper, an adder or the program on LP24 windows cannot be priced.
3. **A distance.** 24 is an upper bound. The thickening is sized for it; the fault distance of a window is at
   most the code's.
4. **Everything the smaller-code study leaves open**: a Y factor, the inter-column gadget, magic-state injection,
   the Clifford layers between windows, circuit-level faults, a decoder, a finite machine
   ([its list](../../CainXuFixedSmallerCode/Resource/README.md#first-unresolved-obligations)).

## Reproduce

[`Tools/reproduce.sh`](Tools/reproduce.sh); the steps are listed in the [guide](../README.md#reproduce).
