# CainXuFixedSmallerCode: resource findings

[Guide](../README.md) · [Inputs](Inputs/README.md) · [Surgery windows, layer and adder](Surgery/README.md) ·
[The serial listing](System/README.md) · [The baseline's findings](../../CainXu2026/Resource/README.md)

## Current evidence

| Milestone | State | Evidence |
|---|---|---|
| The code and its logical basis | done | `LP36.qec` generated from the seed; canonical-basis criterion, pairs, weights and `gamma_A` computed and tested ([Inputs](Inputs/README.md)) |
| One parallel measurement gadget | done | seven windows, the paper's table reproduced, certificate, obligations, compiled, VM-validated ([Surgery](Surgery/README.md#single-windows)) |
| A parallel Toffoli layer of the program's arithmetic | done | `qclaInitG(12, ..)`: 1,012,911,000 ns on 162,276 qubits against 7,562,196,000 ns on 5,188 serially ([Surgery](Surgery/README.md#the-toffoli-layer)) |
| A complete carry-lookahead adder | done at 8 bits, and at 2,086 bits inside the whole program | 8 bits: 12,882,677,000 ns on 96,836 qubits against 36,602,321,000 ns on 5,188 serially ([Surgery](Surgery/README.md#the-adder)). 2,086 bits: 26.9 s against 12,431 s in the listings ([Surgery](Surgery/README.md#what-the-windows-change)) |
| The whole program, serial lowering | listing installed; VM verdict incomplete | the compiler's schedule is 472.8 years on 1,473,589 qubits; the VM validates statements 1 to 4, 7 and 8 and has no verdict for the exponentiation and the inverse transform ([System](System/README.md)) |
| The table lookup | the writing of the table through a cat state; its copy tree and the unlookup's phase grid in windows | one lookup with its addition and unlookup at the paper point: 286.2 s against 13,589 s, VM-validated ([Surgery](Surgery/README.md#the-table-lookup)) |
| The loops that share a word, and a fix-up's ancillas (12 November) | the table write and the power products cut into the loops of their commuting groups, their independent measurements in windows; the two ancillas of a fix-up in lanes; a trip's readouts as one loop body | the same step: 167.1 s, VM-validated; a layer of 36 Toffolis 783.8 ms against 1,083.3 ms ([Surgery](Surgery/README.md#loops-that-share-a-word-and-a-fix-ups-ancillas-12-november)) |
| The order of a layer's fix-ups, layers that overlap, and the release (13 November) | a trip's groups in the order data, off the data, frame updates; a frame helper of its band's width, so that a layer is a packed call and its wait for its states overlaps the layer before it; the release of the address products cut, though it stores into a source register | the same step: 98.3 s on 31.4 million qubits, VM-validated (167.1 s on 21.4 million before); an addition of 2,086 bits 26.9 s against 66.9 s; a layer of 36 Toffolis 486.0 ms against 783.8 ms ([Surgery](Surgery/README.md#the-order-of-a-layers-fix-ups-layers-that-overlap-and-the-release-13-november)) |
| The whole program with windows | lowered, certified, compared with its serial stage, compiled; VM: seven of eight statements, not the exponentiation | 24,594 windows of 492 shapes in a listing of 323 MB: 2.15 years (785.0 days) against 285.7 years for the same lowering without windows ([Surgery](Surgery/README.md#the-whole-program-with-windows)) |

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
| | LP36, serial, lowered and compiled with the options of the windowed stage less the window pass | 9,015,520,722,685,142,000 | 1,474,151 | the compiler's schedule on the lifted machine; VM verdicts on six of eight statements, not on the exponentiation or the inverse transform |
| | LP36, unthickened windows | 67,821,138,683,127,688 | 31,440,282 in one lookup with its addition | the compiler's schedule on the lifted machine; VM verdicts on seven of eight statements and on the unit the exponentiation repeats ([Surgery](Surgery/README.md#the-vms-verdict)) |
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

1. **The products of the table, one address after another.** 39 s of a windowed step of 98 s
   ([the account](Surgery/README.md#one-step-at-the-paper-point)). The first and third measurements of the 1,024
   addresses are layers now; the 1,024 products of X on an ancilla and on the set bits of a word follow one
   another, 33.8 ms each, since all of them act on the word. Each is measured through a cat state in 0.756 ms a
   round; the paper's extractor for such a product is not built, nor its joining over the 59 blocks of a word,
   and with it the write would still be one product a logical cycle. Two family merges are still compiled
   without the simulation of their emitted rounds: the fan-out of the coset preparations and a copy of the
   write that never runs.
2. **The qubits.** 31.4 million in a step, 21 times the serial listing's 1.47 million and 300 times the paper's
   atoms ([the account](Surgery/README.md#the-qubits)). Every ancilla of a Toffoli (the three of its `|CCZ>`
   state, the two of each of its three fix-ups) is a block of its own, of which one logical qubit of 36 is
   used; a layer of 2,085 Toffolis holds them all at once, and since 13 November the three fix-ups' blocks
   together. Ancillas that share a block need a window between the labels of a data block and the labels of
   one port block, and a state delivered into labels; neither is built.
3. **What is left of a Toffoli layer, and the adder's depth.** The addition is 26.9 s of the step: 86 layers,
   each starting 0.12 to 0.56 s after the one before it ([where a layer's time is](Surgery/README.md#five-cuts)).
   Two layers overlap only when their states together fit the 1,160 factories; the three legs of a layer run
   one after another because the three blocks of a state are consecutive and the scheduler, and the VM,
   compare a loop's blocks as a range ([the design note](../../../../docs/design/CANONICAL_LP_SURGERY.md#the-whole-program));
   the next layer's legs wait 69 ms for this layer's measurements off the data. The adder runs the four phases
   of each carry tree one after another, 86 layers where Draper's pairing of the phases gives about 44; paired
   by hand on an addition of 8 bits the time is the same, since the two levels of a pair act on the same
   blocks.
4. **The coset preparations and the inverse Fourier transform.** 199 of the windowed program's 785.0 days,
   the same with and without windows: 2 × 2,086 controlled additions of a constant by a ripple-carry adder
   (133.3 days) and the readout of a 3,029-wire exponent register (65.9 days). They are the baseline program's;
   the paper's estimate has neither.
5. **The compiler's checks of the finished listing on the whole program.** They are not run: C6's trip check
   passed 17 GB. Nor is the allocation check (C5), as for the baseline. The cuts have them; there the trip
   check lists the pairs of overlapping trips it does not prove apart
   ([the counts](Surgery/README.md#the-same-cuts-with-unthickened-windows)), and their order is the VM's verdict.
   A VM verdict for the exponentiation, of the windowed listing and of the serial one, is missing with them:
   the VM walks one lookup with its addition in 6 minutes and the statement has 506,616.
6. **A Y factor, the inter-column gadget, and the injection of a magic state into a block.** The paper constructs
   them; here a CCZ state arrives on three blocks from a factory charged as a machine service.
7. **Fault tolerance.** Outside this study's question since 2026-11-10. The whole program is compiled with
   unthickened windows; the cuts also with the paper's thickening and its obligations.
7. **A finite machine.** Capacities are permissive, and the three bandwidths are lifted for the windowed
   program; the peak is what the schedule uses, not a layout.

## Reproduce

[`Tools/reproduce.sh`](Tools/reproduce.sh); the steps are listed in the [guide](../README.md#reproduce).
