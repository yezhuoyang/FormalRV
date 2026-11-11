# CainXuFixedSmallerCode: resource findings

[Guide](../README.md) · [Inputs](Inputs/README.md) · [Surgery windows, layer and adder](Surgery/README.md) ·
[The serial listing](System/README.md) · [The baseline's findings](../../CainXu2026/Resource/README.md)

## Current evidence

| Milestone | State | Evidence |
|---|---|---|
| The code and its logical basis | done | `LP36.qec` generated from the seed; canonical-basis criterion, pairs, weights and `gamma_A` computed and tested ([Inputs](Inputs/README.md)) |
| One parallel measurement gadget | done | seven windows, the paper's table reproduced, certificate, obligations, compiled, VM-validated ([Surgery](Surgery/README.md#single-windows)) |
| A parallel Toffoli layer of the program's arithmetic | done | `qclaInitG(12, ..)`: 1,012,911,000 ns on 162,276 qubits against 7,562,196,000 ns on 5,188 serially ([Surgery](Surgery/README.md#the-toffoli-layer)) |
| A complete carry-lookahead adder | done at 8 bits, and at 2,086 bits inside the whole program | 8 bits: 12,882,677,000 ns on 96,836 qubits against 36,602,321,000 ns on 5,188 serially ([Surgery](Surgery/README.md#the-adder)). 2,086 bits: 82.5 s against 14,758 s in the listings ([Surgery](Surgery/README.md#what-the-windows-change)) |
| The whole program, serial lowering | listing installed; VM verdict incomplete | the compiler's schedule is 472.8 years on 1,473,589 qubits; the VM validates statements 1 to 4, 7 and 8 and has no verdict for the exponentiation and the inverse transform ([System](System/README.md)) |
| The whole program with windows | lowered, certified, compared with its serial stage, compiled; VM: seven of eight statements, not the exponentiation | 24,020 windows of 316 shapes in a listing of 190 MB: 218.9 years against 477.8 for the same lowering without windows ([Surgery](Surgery/README.md#the-whole-program-with-windows)) |

## The same logical baseline, three ways

Every row is the same logical gadget of `CainXu2026.qppm`, compiled by the same staged compiler and judged by the
same VM on the baseline's latencies.

| Program | Code and lowering | Runtime bound (ns) | Peak qubits | Evidence |
|---|---|---:|---:|---|
| Layer of 12 Toffolis | LP24, the baseline's basis, serial | 41,971,236,000 | 45,152 | VM, [`Surgery/Layer/initG12.lp24.vm.json`](Surgery/Layer/initG12.lp24.vm.json); 12 times the baseline's Toffoli step |
| | LP36, serial | 7,562,196,000 | 5,188 | VM, [`Surgery/Layer`](Surgery/Layer) |
| | LP36, windows | 1,012,911,000 | 162,276 | VM, the same |
| | LP36, unthickened windows | 1,021,911,000 | 126,348 | VM, the same |
| | the paper's premise | 40,000,000 | not stated | 2d cycles of 1 ms for a layer (`main.tex` l.226, l.766) |
| 8-bit adder | LP24, the baseline's basis, serial | 215,479,454,000 | 45,152 | VM, [`Surgery/Adder/add8.lp24.vm.json`](Surgery/Adder/add8.lp24.vm.json) |
| | LP36, serial | 36,602,321,000 | 5,188 | VM, [`Surgery/Adder`](Surgery/Adder) |
| | LP36, windows | 12,882,677,000 | 96,836 | VM, the same |
| | LP36, unthickened windows | 12,855,877,000 | 74,798 | VM, the same |
| Whole program | LP24, serial (the baseline of record) | 80,178,156,211,480,799,000 | 400,371 | VM, 18 pieces |
| | LP36, serial | 14,920,606,017,535,817,000 | 1,473,589 | the compiler's schedule; VM verdicts on six of eight statements, not on the exponentiation |
| | LP36, serial, lowered with the options of the windowed stage less the window pass | 15,077,489,123,680,365,000 | 1,474,151 | the compiler's schedule on the lifted machine; VM verdicts on the same six statements |
| | LP36, unthickened windows | 6,907,835,569,335,751,200 | 19,382,106 in one lookup with its addition | the compiler's schedule on the lifted machine; VM verdicts on seven of eight statements and on the unit the exponentiation repeats ([Surgery](Surgery/README.md#the-vms-verdict)) |
| | the paper's estimate | 8,380,800,000,000,000 (97 days) | about 102,000 atoms | an adder-depth estimate, not a schedule |

## What the windows cost

The paper's table for this code gives an ancilla of 1.3 times the block for single-body measurements of every
label and 3.2 times for 18 two-body Clifford products; the generated windows have exactly those sizes. In the
compiled layer the qubits in use rise from 5,188 to 162,276, a factor 31, for a runtime 7.5 times shorter:

- each of twelve Toffolis holds three port blocks (1,404 data qubits and their measure qubits) for the whole
  layer instead of one Toffoli's at a time;
- a window holds 6,864 ancilla qubits (312 of them bridge qubits) and one check qubit for each of its 12,636
  rows;
- twelve factories run at once, each with its declared workspace.

The product of runtime and peak qubits rises from 3.9·10^13 to 1.6·10^14 qubit-ns, a factor 4.2 (with peak
qubits, so an upper bound of the volume on both sides). On this machine model the parallel layer buys time with
more than proportional space.

## First unresolved obligations

In the order they block the full result:

1. **The table lookup.** 97.5% of the windowed program's time
   ([the account](Surgery/README.md#what-the-windows-change)). Of one lookup's 13,299 s, 9,362 s are 1,024
   products of high weight (X on an ancilla and on every set bit of a 2,048-bit word), each measured through
   one helper qubit coupled to the word's bits one after another, 0.45 s a round: the paper's extractor for
   such a product is not built. 3,920 s are the two copies of the address bits, 1,023 controlled-NOTs each,
   one at a time (97 s) in a loop nest scheduled at the pitch of its largest bound (1,864 s of waiting each
   way). The coset preparations are ripple-carry additions, which have no Toffoli layer.
2. **The legs of a Toffoli layer together.** They run one after another because the three blocks of a `|CCZ>`
   state are consecutive and the scheduler compares footprints as ranges
   ([the design note](../../../../docs/design/CANONICAL_LP_SURGERY.md#the-whole-program)).
3. **The compiler's checks of the finished listing on the whole program.** They are not run: C6's trip check
   passed 17 GB. Nor is the allocation check (C5), as for the baseline. The cuts have them; there the trip
   check lists the pairs of overlapping trips it does not prove apart
   ([the counts](Surgery/README.md#the-same-cuts-with-unthickened-windows)), and their order is the VM's verdict.
   A VM verdict for the exponentiation, of the windowed listing and of the serial one, is the fourth: the VM
   walks one lookup with its addition in 6 minutes and the statement has 506,616.
4. **A Y factor, the inter-column gadget, and the injection of a magic state into a block.** The paper constructs
   them; here a CCZ state arrives on three blocks from a factory charged as a machine service.
5. **Fault tolerance.** Outside this study's question since 2026-11-10. The whole program is compiled with
   unthickened windows; the cuts also with the paper's thickening and its obligations.
6. **A finite machine.** Capacities are permissive, and the three bandwidths are lifted for the windowed
   program; the peak is what the schedule uses, not a layout.

## Reproduce

[`Tools/reproduce.sh`](Tools/reproduce.sh); the steps are listed in the [guide](../README.md#reproduce).
