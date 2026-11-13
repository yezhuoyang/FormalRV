# CainXuFixedSmallerCode: surgery windows, the Toffoli layer and the adder

[Resource findings](../README.md) · [Guide](../../README.md) · [The construction](../../../../../docs/design/CANONICAL_LP_SURGERY.md)

A window is one merged code: the data blocks, an ancilla system built from the columns and rows of the measured
logical operators, and `d = 20` rounds of its checks. The windows of the first three sections are thickened to
`m = 4` layers with `t = 5` parallel copies of each weight-2 edge, the paper's values for this code
(`m = gamma_A`, `m t = d`). Thickening serves a window's fault distance only: what it measures, the checks of
the chain on it and the VM's verdict do not depend on it. Fault tolerance is outside this study's question
(owner, 2026-11-10: the correctness of the parallel surgery and its fit in the chain), so the
[fourth section](#the-same-cuts-with-unthickened-windows) runs the same cuts with windows of one layer and one
copy, and the [whole program](#the-whole-program-with-windows) is lowered, compiled and run through the VM that
way.

Each row below was produced by [`../Tools/reproduce.sh`](../Tools/reproduce.sh) and is stored as the tool's
report (`*.report.json` or `*.obligations.json`: the admission result, the sizes and the seven obligations), the
comparison of a windowed stage with its serial stage (`*.trace.json`, [below](#the-windowed-stage-against-the-serial-stage))
and the VM's report of the compiled window (`*.vm.json`). The VM runs as for the baseline:
`FORMALRV_VM_ACTUAL_SERVICES=1 --json --validate-resources --provenance`, on
[`../Inputs/CainXuFixedSmallerCode.machine`](../Inputs/README.md); the whole program with windows is on
[`CainXuFixedSmallerCode.windows.machine`](../Inputs/README.md#cainxufixedsmallercodewindowsmachine).

**Receipts replaced on 2026-11-10.** The adder's windowed stages installed on 2026-11-09 and 2026-11-10 were
wrong programs: in the P and C levels of the carry tree the frames kept reading the record bands of merges that
had moved into windows, bands nothing writes any more. The certificate, the staged compiler and the VM had
passed them; the comparison with the serial stage did not. The window pass is fixed, every windowed stage here
is regenerated, and its `*.trace.json` says that it does its serial stage's operations. The resource figures of
those stages were the ones below within the change of the next paragraph, since a frame costs the same whatever
it reads.

**The carry tree's levels on the way down.** Two of the four phases of the carry tree walk its levels
downwards. The copy pass gave only ascending loops their literal copies, so those levels had no window; it
unrolls a descending loop too now. The adder has 51 windows where it had 42, and its windowed time fell from
16.8 s to 12.9 s.

## Single windows

`reproduce.sh OUT windows`; receipts in [`Windows/`](Windows). The first three rows are the three rows of the
paper's resource table for this code (Table high-rate-two-body-addressable), which the generated windows match
exactly; `compiler/test/lp_surgery.ml` asserts the match.

| Window | Products | Vertex checks | Ancilla qubits | Flux checks | Rows a round | Logical qubits kept | VM: runtime (ns) | VM: peak qubits |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `all-z` | `Z` of all 36 labels of a block | 432 | 612 | 216 | 1,080 | 0 | 10,021,000 | 4,752 |
| `pairs-z` | 18 products `Z Z` on disjoint pairs | 432 | 972 | 774 | 1,638 | 18 | 10,021,000 | 6,786 |
| `pairs-xz` | 18 products `X Z` on disjoint pairs | 720 | 1,476 | 990 | 2,142 | 18 | 10,821,000 | 8,802 |
| `star1` | `Z` of a data label times `Z` of label 0 of one port block | 584 | 1,034 | 463 | 1,911 | 71 | 27,441,000 | 4,776 |
| `star3` | the three legs of one Toffoli (`Z`, `Z`, `X` of three data labels, each with a port) | 1,464 | 2,598 | 1,173 | 4,365 | 141 | 27,841,000 | 12,024 |
| `star12` | twelve such legs with twelve ports | 4,128 | 7,368 | 3,396 | 13,140 | 456 | 35,441,000 | 42,372 |
| `star36` | 36 legs, every label of the data block, with 36 ports | 11,232 | 20,088 | 9,324 | 36,540 | 1,296 | 35,441,000 | 123,300 |

Every window is admitted by the surgery certificate and every obligation holds. The merged code's checks have
weight at most 12 and its qubits degree at most 12, against 10 and 10 for the code. A window over several blocks
(`star`) joins the information vertex of each data label to that of its port by 5 bridge qubits in each of the 4
layers; the port blocks are blocks of the same code with the state on label 0. A one-block window takes 0.5 ms a
round on this machine. A window over several blocks takes 1.3 to 1.8 ms: its compiled round runs the data
block's checks and then the port blocks' checks together, since the two share the bridge qubits.

## The Toffoli layer

`reproduce.sh OUT layer`; receipts in [`Layer/`](Layer). The program is the first gadget of the installed
logical stage, `qclaInitG`, called as `qclaInitG(12, 0, 12, 1, 23)`: the first layer of the carry-lookahead
adder, twelve Toffolis on 36 wires. Each Toffoli prepares a `|CCZ>` state on three port blocks, measures
`Z Z`, `Z Z` and `X Z` between its three wires and the three ports, measures the ports out, and applies up to
three conditional `CZ`-type fix-ups, each through a `|Y+>` state and further two-body measurements.

| | Serial lowering | With windows |
|---|---:|---:|
| `.qec` stage (md5) | `d4822873bfff166e180ce596f023927b` | `7d61b98ff816b2b4e130009a30cfaae7` |
| Windows | none | 9 windows of 5 shapes, 12 products each; each a data block and 12 port blocks |
| A window's ancilla | | 6,864 qubits, 312 of them bridge qubits; 12,636 rows a round (5,616 code checks, 3,840 vertex checks, 3,180 flux checks) |
| Certificate and obligations | | 5 of 5 systems admitted; 35 of 35 obligations hold |
| The windowed stage against the serial one | | 1 gadget with windows, the same operations (108 products) |
| Staged compiler, check C2 | | 6,862 emitted rows of 7 round units measure their merged rows (one round unit for the ports of every window with one port factor) |
| **VM runtime bound** | **7,562,196,000 ns** | **1,012,911,000 ns** |
| **VM peak qubits** | 5,188 | **162,276** |
| VM: factories in use at once; decoders | 1; 19 | 12; 145 |

The three windows of the Toffolis' legs are the paper's "one layer of parallel `ZZ` between factory and
processor"; the six that follow are the fix-ups, which the paper counts as two more layers. The windowed lowering
uses the options `surgery-windows, lp-windows, uniform-fixups, split-residues, window-copies`: a fix-up is
measured for every Toffoli of the layer and its outcome used where the condition holds.

The same cut on the baseline's code, LP24 with its declared basis, lowered serially on the baseline's machine
(`reproduce.sh OUT baseline`): 41,971,236,000 ns on 45,152 qubits, twelve times the baseline listing's Toffoli
step.

Where the 1,012.9 ms go. The first window opens at 240 ms, the declared latency of the CCZ factory. A window is
20 rounds of 1.662 ms, 33.2 ms, and the next opens about 34 ms later; three leg windows end near 343 ms. The
remaining 670 ms hold the six fix-up windows and the serial work between them (the `|Y+>` preparations and the
port readouts). Against the paper's 40 ms for the layer (2d cycles of 1 ms): 25 times; without the factory's
latency, 19 times.

## The adder

`reproduce.sh OUT adder`; receipts in [`Adder/`](Adder). The program is the installed logical stage's gadgets up
to `qclaInPlaceStd` and the call `qclaInPlaceStd(8, 3)`: the complete in-place carry-lookahead adder on two 8-bit
registers (the propagate and generate layers, the carry tree up and down, the sum, and the uncomputation), 36
wires in one block. It is the adder the program runs at 2,086 bits; 8 bits is the size compiled here.

| | Serial lowering | With windows |
|---|---:|---:|
| `.qec` stage (md5) | `72488a825f3a97b48b37ae43e6083208` | `72ee0953a9e33e17e1e908f659dfe7ed` |
| Windows | none | 51 windows of 31 shapes: 18 of 3 products, 11 of 7, 11 of 6, 9 of 2, 2 of 8 (231 products) |
| Certificate and obligations | | 31 of 31 systems admitted; 217 of 217 obligations hold |
| The windowed stage against the serial one | | 8 gadgets with windows, the same operations (1,134 of them) |
| Staged compiler, check C2 | | 31,546 emitted rows of 33 round units measure their merged rows |
| **VM runtime bound** | **36,602,321,000 ns** | **12,882,677,000 ns** |
| **VM peak qubits** | 5,188 | **96,836** |
| VM: factories in use at once; decoders | 1; 19 | 7; 85 |

The same cut on the baseline's LP24, serial: 215,479,454,000 ns on 45,152 qubits.

The adder gains a factor 2.8 where the layer gains 7.5. At 8 bits a window holds two to eight products and
costs the same 20 rounds as one of twelve, and the `|CCZ>` factory's 240 ms opens every Toffoli layer; the
port readouts and the fix-ups' preparations between windows are lowered one measurement after another. At
2,086 bits the same adder gains a factor 179 ([below](#the-whole-program-with-windows)).

## The same cuts with unthickened windows

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT layer` and `.. adder`; receipts `Layer/initG12.unthickened.*` and
`Adder/add8.unthickened.*` (the certificate's report of the stage's statements and systems, the comparison with
the serial stage, and the VM's report).

| | The Toffoli layer | The 8-bit adder |
|---|---:|---:|
| `.qec` stage (md5) | `70f5f309fffe42b4b64a85d6c4313b32` | `4c0a970235e5adcb3440b3910bd0450b` |
| Windows | 9 of 5 shapes | 51 of 31 shapes |
| A window's ancilla | 1,476 qubits (12 of them bridge qubits) for a window of 12 products, against 6,864 thickened | |
| Certificate | statements admitted; 5 of 5 systems admitted | statements admitted; 31 of 31 systems admitted |
| The windowed stage against the serial one | the same operations | the same operations |
| Staged compiler, check C2 | 3,590 emitted rows of 7 round units measure their merged rows | 16,781 rows of 33 round units |
| **VM runtime bound** | **1,021,911,000 ns** | **12,855,877,000 ns** |
| **VM peak qubits** | **126,348** | **74,798** |
| Staged compile; VM | 12 s; 9 s | 159 s, 2.1 GB; 30 s |

The runtime is the thickened one within 1% (the round count is the same and a round's length is set by the
code's checks); the qubits fall by a fifth, since most of a window's footprint is its port blocks. The serial
figures are the ones above: 7,562,196,000 ns and 36,602,321,000 ns on 5,188 qubits.

**What the compiler leaves open on the windowed cuts.** Every check of the staged compiler runs on the cuts
and none refuses. Its check of a loop's trips on the finished listing (C6 trips) does not prove every pair
apart: it lists the pairs of operations of two overlapping trips whose ancilla ranges it cannot separate, and
their order is then the VM's to judge (its `QUBIT_BUSY` rule). On the serial cuts it lists none. With windows:

| Cut | Pairs examined | Listed as unverified |
|---|---:|---:|
| The Toffoli layer (both thicknesses) | 151,940 | 51,818 |
| The 8-bit adder, unthickened | 1,051,416 | 263,215 |
| The 8-bit adder, thickened | 1,050,771 | 263,215 |
| The layer of 720 Toffolis ([capacity](#what-the-compile-needed)) | 191,888 | 65,121 |

All but a few hundred are an operation of one trip of a loop over wires or levels against the next trip's
(`trip k+1's .. not proved after trip k's .. ends, on cells not proved apart`); the rest (18 on the layer, 231
on the adder) are a window's next round against the round of its port part. On the layer of 720, whose windows
are loops over runs of blocks as in the whole program, 9 of the lines are those loops themselves: `the trips of
the loop over rv_run_k may overlap and are not compared (a symbolic length ..)`. The VM validates each of these
listings. The allocation check (C5) proves every separation on the cuts (5,229 on the unthickened adder, 1,311
on the layer of 720).

## The table lookup

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT lookup` and `.. step`. Receipts in [`Lookup/`](Lookup).

In the windowed listing of 10 November the table lookup was 97.9% of a step, and none of it was a layer of
Toffolis ([what the windows changed then](#what-the-windows-change)). Three of its parts are lowered another
way since 11 November. Each is an option of the compiler, off unless named; the baseline's program is unchanged.

| Part of a lookup | As it was | As it is | Option |
|---|---|---|---|
| The writing of the table: for each address, one product of X on an ancilla and on the set bits of a 2,048-bit word | measured through one check qubit a round, one `fanLadderX` call a bit: 452.6 ms a round | measured through a cat state, a cat qubit for every site of every bit: the bits of one label in one gate layer, the 36 labels in 15 layers a round | `cat-labels` (System), `literal-families` (QEC) |
| The copies of the address bits to their 1,023 lines, and back | 1,023 controlled-NOTs one at a time (97 s), in a loop nest scheduled at its largest level (1,960 s) | the nest written out level by level: the copies of a level are windows | `unroll-levels` (QEC) |
| The phase grid of the unlookup: 1,024 controlled-Z gates, each taken or not by a parity of the measured word | one after another, 139.6 ms each | the grid written out layer by layer: the two products of a gate with its ports are windows over the 32 gates of a layer | `unroll-levels` (QEC) |

The cat is not the paper's gadget for a product of high weight. That is the extractor, an ancilla graph on a
block that measures any product of its logical operators, joined over blocks by bridges; it is not built here.
A round of the table's product holds a cat of 40,980 qubits and couples each to one data qubit, which is not
fault tolerant; the windows of the other two rows are the paper's surgery, unthickened as in the whole program.

### Loops that share a word, and a fix-up's ancillas (12 November)

Three more options of the window pass, off unless named
([what each does](../../../../../docs/design/QPPM_TO_QEC_PASSES.md)):

| What | As it was on 11 November | As it is | Option |
|---|---|---|---|
| The writing of the table: for each address `Z Z` of its line with an ancilla, the product on the word, Z of the ancilla | one loop over the addresses, no window, since every address's product is on the same word: 101.8 ms an address | the loop cut into the loops of its groups: the 1,024 `Z Z` are windows over the blocks of lines, the `Z` readouts run together, the products follow one another: 33.8 ms an address | `commuting-groups` |
| The power products of the unlookup: Toffolis that share a control | a loop of no window, for the same reason | cut the same way: the products on other wires than the shared control are windows | `commuting-groups` |
| A fix-up of a Toffoli: two ancillas a trip, one measured with one register and one with another | the two ancillas of a trip side by side: the two windows, the two preparations and the two readouts one after the other | each ancilla's blocks in a band of their own: the two windows together, and the two preparations | `port-lanes` |
| The X readouts of a Toffoli's three ports, and the two of a fix-up | a loop for each, one after the other | one loop: a trip's readouts are on different blocks and run together | `trip-bodies` |

A cut is made where every statement before it commutes with every statement after it at any other trip: no
common wire, or one and the same Pauli letter on it (two X products on the word; an X frame behind an X
product). [The comparison with the serial stage](#the-windowed-stage-against-the-serial-stage) reads a
qubit's operations by runs of one letter for that, and reads the table's product.

### Three cuts

| Cut | Lowering | 10 November (ns) | 11 November (ns) | Now (ns) | Peak qubits now |
|---|---|---:|---:|---:|---:|
| A lookup of 8 words of 80 bits (`decodedQROMSegCoh(3, 80, ..)`) | serial | 14,524,759,000 | 11,437,943,000 | 11,437,943,000 | 8,788 |
| | with windows | 9,968,039,000 | 6,315,859,000 | **5,418,362,000** | 51,252 |
| A phase grid of 16 gates (`maskedPhaseParity(8, 2, 2, ..)`) | serial | 2,232,912,000 | 2,232,912,000 | 2,232,912,000 | 4,718 |
| | with windows | no window | 1,161,214,000 | **953,164,000** | 19,472 |
| A layer of 36 Toffolis on three blocks (`qclaInitG(36, 0, 36, 1, 72)`) | serial | | 22,653,072,000 | 22,653,072,000 | 9,225 |
| | with windows | | 1,083,345,000 | **783,826,000** | 411,120 |

Every row is `RESOURCE_VALIDATED` by the VM, the first two with any table of that size as input. `OLD=1` and
`OLD=2` of the `lookup` step give the two older columns; their VM reports are the `.before.` and `.nov11.`
files of [`Lookup/`](Lookup). The lookup has 43 windows of 19 shapes (42 of 18 on
11 November), all admitted, and 7 of its 7 gadgets with windows do their serial stage's operations, the table
write among them; the grid has 13 windows of 9 shapes and the layer 12 of 6, and their gadgets do. In the
lookup one address of the write is 33.7 ms where it was 101.8 ms on 11 November and 440.4 ms before; a round of
its product is 0.756 ms as on 11 November (17.68 ms before).

**Where a Toffoli layer's time is.** The layer of 36 took 1,083.3 ms: 240 ms waiting for its 36 `|CCZ>`
states, three windows of 42 ms one after the other for the three legs, three loops of port readouts of 22.7 ms,
and three fix-ups of 215 ms each (two preparations, two windows, two measurements between the two ancillas, two
readouts, all one after the other). At 783.8 ms the two windows and the two preparations of a fix-up run
together, and so do a trip's readouts. What is left is in [what is left](#one-step-at-the-paper-point).

### One step at the paper point

`cxLaRunwayAt` with the program's arguments: one lookup of 1,024 words of 2,048 bits, the addition of 2,086
bits and the unlookup, the unit the exponentiation repeats 506,616 times. Cut from the program and closed on
that call: 10,192 windows of 463 shapes in 2,043 statements (stage md5 `097f9cf9f1e15060cd522ee6c2e060ce`),
every system admitted, and 59 of 59 gadgets with windows do their serial stage's operations (159,779 products;
4,982,510 operations of each stage compared, four million of them the frames of the table write). The listing
(203,011,645 bytes, md5 `dcc0c29552396339825bd67a73121cdf`) is compiled as the whole program is, without the
checks of the finished listing.

**VM: `RESOURCE_VALIDATED`, 167,123,503,837 ns on 21,355,092 qubits**, against 286,244,154,837 ns on 19,382,682
qubits on 11 November and 13,591,250,526,790 ns for the same unit in the listing of 10 November.

| Part of the step (the listing's spans, s) | 10 November | 11 November | Now |
|---|---:|---:|---:|
| The copies of the address bits (`decQROMCopies`) | 1,960.4 | 5.63 | 5.63 |
| The ten levels of the address decode (`decQROMLevel`) | | 10.84 | 8.74 |
| The writing of the table (`decQROMWrite`) | 9,362.3 | 108.39 | 38.88 |
| The ten levels undone (`decQROMUnlevel`) | | 5.09 | 4.46 |
| The copies undone (`decQROMCopiesInv`) | 1,960.4 | 5.63 | 5.72 |
| **The lookup** (`decodedQROMSegCoh`) | 13,299.3 | 135.76 | **63.52** |
| **The addition** (`qclaRunwayAddC`) | 82.5 | 82.52 | **66.90** |
| The two power products of the address halves (`powerProduct`) | | | 10.67 |
| The phase grid (`maskedPhaseParity`) | | 12.11 | 8.73 |
| The release of the power products (`powerProductRelease`) | | | 16.57 |
| The power products and their release together | | 54.0 | 27.24 |
| **The unlookup** (`cxUnlookup`) | 207 | 67.97 | **36.70** |
| **The step** (`cxLaRunwayAt`) | 13,589 | 286.24 | **167.12** |

The listings of 10 and 11 November are not kept, so their columns have the parts recorded then; the unlookup
of 10 November is the step less the lookup and the addition. A compile with the cat and the copy tree's clock
only (`level-clocks`, which covers the copies and not their undoing) gave a step of 2,462.9 s, VM
`RESOURCE_VALIDATED`, with the phase grid at 142.9 s and the copies undone still at 1,960.5 s.

**What is left in the lookup.** The write is 38.9 s: the 1,024 products one address after another, 33.8 ms
each (20 rounds of the product at 0.756 ms, then 20 rounds of the word's blocks at 0.891 ms), and 4.1 s of
frames, two on each bit of each word. The products all act on the word, so no two are measured at once; the
paper's surgery measures one product of high weight on a block in a logical cycle, which is 1,024 cycles for a
table of this size, 18.2 s at this listing's round.

**What is left in the addition.** 66.9 s for 86 layers of Toffolis: a layer is 0.63 to 0.87 s whatever its
size (the last level of the carry tree has one Toffoli).
- 240 ms of a layer is the wait for its `|CCZ>` states. The request is the layer's first statement, and a
  layer is a gadget of its own: the states of the next layer are not made while this one runs. Two calls that
  follow one another use one ancilla frame, so the next call cannot start before this one ends; the staged
  compiler's `call-windows` gains 72 ms of the 240 on two layers in a row.
- The three legs of a layer run one after the other (3 × 42 ms), though they are on three registers: the three
  blocks of a `|CCZ>` state are consecutive, so the ports of the three windows alternate, and the scheduler
  reads the blocks of a loop as a range. A magic state is a band of blocks, so the lanes of a fix-up's
  ancillas do not apply; the scheduler would have to read a footprint with its stride.
- A fix-up is 130 ms: its preparations (19 ms), a window (42 ms), the two measurements between its two
  ancillas one after the other (45 ms), the readouts (23 ms). The three fix-ups of a layer share registers two
  by two and follow one another.
- The adder has 86 Toffoli layers where Draper's pairing of the carry tree's phases gives about 44. The pass
  that pairs them (`interleave-carry`) puts two levels in one trip; for a gain the scheduler must run two calls
  together, which meets the same ancilla frame.

**What checks the product.** The staged compiler simulates the statements it emits for a family merge (C2).
For the table's product it simulates the same emission at the product's first 80 bits, with four patterns of
the table, and reads the whole emission gate by gate: in each of the 20 rounds every bit has, under its own
table cell, the controlled X gates of its declared row on its declared block, each once from a cat qubit
(819,200 contacts). What is not checked on the whole product is that a cat of 40,980 qubits is prepared and
read as the simulated one of 1,620 is.

**A gap in the listing of 10 November.** That simulation never ran on a gadget copy with the word width pinned:
the mask `2^(W - (j + 1))` does not evaluate from `W = 63`, the compiler took no instance, and it printed
`side condition: .. no instance of the family merge was found to simulate` without refusing. The table write
of the listing installed on 10 November was compiled that way (the cut reproduces it with `OLD=1`). With
`cat-labels` the instance is taken.

## The whole program with windows

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT full-windows`, then `.. full-compile` and `.. full-vm`; `STAGE=reference`
on the last two for the serial stage. Receipts in [`Program/`](Program): the certificate's report, the comparison
with the serial stage, the compiler's report and one VM report per piece. The stage and the listing are not
installed (14 MB and 269 MB); the receipts name them by md5 and the three steps make them again.

The figures are of 12 November, with [the table lookup and the fix-ups lowered as above](#the-table-lookup).
Two earlier listings are replaced: that of 10 November (md5 `4264690e662ee81a6d2f2a1507a52602`, 218.9 years; the
`OLD=1` of the `lookup` step has its lowering options) and that of 11 November (md5
`440a33dd09aee5662fc09da1c897c295`, 1,947.5 days; `OLD=2`).

| Step of the chain | Result on the whole program, unthickened windows |
|---|---|
| `.prog` to `.qppm` | the installed logical stage (the baseline's) |
| `.qppm` to `.qec` with windows | **24,556 windows of 481 shapes** carrying 356,734 products, written as 4,369 statements (a run of blocks is one loop) in 128 of the stage's 249 gadgets (231 of them copies specialized to their arguments). 14,326,105 bytes, md5 `88181d5fa651326e82880e4359380c7b` |
| Surgery certificate | **the stage's statements admitted, 481 of 481 window systems admitted** |
| The windowed stage against the serial one | **128 of 128 gadgets with windows do their serial stage's operations**, 10,129,327 of them on 1,621,163 logical qubits, outcomes and source cells; 8.4 million are the frames of the two copies of the table write (serial stage: the same options less the window pass, md5 `1fedaf22951906ba8ba7277dea5a6e55`, as on 11 November) |
| `.qec` to `.sysprog` (staged compiler) | 2,486 s, 14 GB: **a listing of 748 units**, 268,600,442 bytes, 3,247,480 lines, md5 `2da98330b9d24ed5a658f478d0bb3958`. 864 helper checks and 5,595 merges match `LP36`; **249,061 emitted rows of 483 round units measure their signed merged rows** (C2); the two copies of the table write that run are simulated at their first 80 bits and their 1,638,400 contacts read against the declared rows; 102,071 scheduled segments within every machine service (C6 capacity); P4, P5 and P6 keep the operations of every unit (2,247 comparisons). The compiler's checks of the finished listing (K6 on the listing, C6 spans and trips, L1, L2) and its allocation check (C5) are **not run**: see below |
| VM | **7 of the program's 8 statements are `RESOURCE_VALIDATED`**, with no gadget contract inferred: the two coset preparations, the Hadamards, `X(ctrlWire)`, the inverse Fourier transform, the exponent measurement and the final measurements. Of the eighth, the exponentiation, the VM validates the unit it repeats 506,616 times (one table lookup with its addition and unlookup) and its empty tail loop; its walk of the whole statement was not started again ([the verdict](#the-vms-verdict)) |

### What the compile needed

The 8-bit adder compiled as it was. The whole program met, in this order
([the design note](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-whole-program) has each with its cause):

1. **Memory before scheduling.** One window statement per data block is 20,168 statements; the compiler passed
   12 GB simulating their rows. The pass writes a run of blocks as one loop now (`window-runs`) and declares the
   ports' part once.
2. **The baseline machine's classical bandwidth.** `C6: classical_data_bandwidth load 2617056 at t=0 exceeds
   the machine's 305344`, and the compiler finds no second plan. The listing is compiled on
   [`CainXuFixedSmallerCode.windows.machine`](../Inputs/README.md#cainxufixedsmallercodewindowsmachine), the
   three bandwidths lifted; the serial schedule is the same on both machines. `reproduce.sh OUT capacity` shows
   the refusal and the lifted verdict on a layer of 720 Toffolis (20 blocks a register; 183 windows in 15
   statements, stage md5 `fcb3e639ad458357d3f2c2dde85ab6a3`): refused at 3,196,802 bits/µs against 973,648,
   then `RESOURCE_VALIDATED`, 1,129,012,000 ns on 6,249,456 qubits (receipts in [`Capacity/`](Capacity)).
3. **A span no machine integer holds.** A copy of the exponentiation with its 606 trips written out lasts more
   than 2^62 ns, and the scheduler refuses the product. The copies are made at the paper point less
   `numMults`; the compile and the VM read 606 at the point.
4. **A gadget nothing calls.** The general form of the exponentiation, reached by no call once every call goes
   to a copy, fails the compiler's span check. `--closed-program` leaves such gadgets out after the copies: 249
   of 327 stay.
5. **The checks of the finished listing.** C6's trip check keeps a note for every pair of operations of a loop
   that it does not prove apart, and passed 17 GB on a 24 GB machine. `SYSC_LISTING_CHECKS=off`: the listing is
   final before those checks and its text is the same. So this listing has the checks made while it is built
   (C2, C4, C6 capacity, K4 to K6 per unit) and the VM's, not K6, C6 spans, C6 trips, L1 and L2 on the finished
   text. The cuts above have them all, with [the pairs C6 trips lists there](#the-same-cuts-with-unthickened-windows).
   The allocation check (C5) is not run either (`SYSC_C5=off`), as for the baseline's listing and this study's
   serial one.
6. **The table lookup** (11 November) and **the loops that share a word** (12 November):
   [above](#the-table-lookup). The compile with them peaks at 14 GB where it peaked at 9.4 GB.

**Two side conditions the compiler prints.** Both are family merges it does not simulate (`no instance of the
family merge was found to simulate`), in gadgets `cat-labels` does not take:
- `cPrepMasked`, the fan-out of the control over the register in the coset preparations: its bits are selected
  by a constant, not by table cells, so it keeps the lowering of 10 November (9.3 s a fan-out, 2% of a coset
  preparation). It runs, and its product is not simulated at its size.
- a third copy of the table write, with the target register left a formal: it is reached only from the
  exponentiation's tail loop, which has no trip at 606 multiplications.

### What the windows change

Times are the listings' own (a gadget's declared span, a call's start); the serial column is the same source
lowered with the same options less the window pass and compiled on the same machine with the same options
(`STAGE=reference`; listing md5 `14a4a4b645acd6bd820a8dd4b02adce7`, 37,926,600 bytes).

| | Serial | With windows | Ratio |
|---|---:|---:|---:|
| A layer of 2,085 Toffolis (`qclaInitG`) | 1,311.99 s | 1.376 s | 954 |
| A layer of 2,086 CNOTs (`qclaInitP`) | 197.12 s | 0.135 s | 1,456 |
| The carry tree (`qclaCarry`: four phases of 11 levels) | 5,672.9 s | 31.8 s | 178 |
| **An addition of 2,086 bits** (`qclaInPlace`) | 14,757.9 s (4.1 h) | **66.9 s** | **221** |
| The table lookup before it (`decodedQROMSegCoh`, 1,024 entries of 2,048 bits) | 3,276.0 s | 63.5 s | 52 |
| The unlookup after it (`cxUnlookup`) | 554.9 s | 36.7 s | 15 |
| One lookup, addition and unlookup (`cxLaRunwayAt`) | 18,588.8 s (5.2 h) | 167.1 s | 111 |
| A pass of a multiplication (418 of those, with the copies of the exponent's window) | 7,770,907 s | 70,635 s | 110 |
| **The whole program** | **9,440,633,492,924,301,000 ns (299.2 years)** | **107,901,795,164,992,200 ns (1,248.9 days, 3.42 years)** | **87** |

The windowed column's parts of a step are those of [the step as a cut](#one-step-at-the-paper-point), the
same units. On 10 November the same table ended at 477.8 years against 218.9, a ratio of 2.18: the lookup was
97.9% of a windowed step and was scheduled the same way in both columns. On 11 November, with the lookup
lowered as above, a windowed step was 286.2 s and the program 1,947.5 days (a ratio of 56). With the table
write cut and the fix-ups' ancillas in lanes it is 167.1 s: 63.5 s the lookup (38.9 s of it the writing of
the table, its products one address after another), 66.9 s the addition, 36.7 s the unlookup. The serial
column is the listing of 11 November: its lookup and unlookup keep their Toffolis and copies one at a time.

**What the program's 1,248.9 days are.** 990.9 days the exponentiation (506,616 steps of 169.0 s with the
copies of the exponent's window), 188.8 days the two coset preparations, 69.2 days the inverse Fourier
transform and the rest. The coset preparations are 2,086 controlled additions of a constant each, 64 minutes
an addition: a ripple-carry adder (`relocAdder`, 1.83 s a bit, 3,819 s), which has no layer of Toffolis to put
in a window, between two fan-outs of the control over the register (`cPrepMasked`). They and the transform are
the same with and without windows, and are now a fifth of the program.

The three legs of a Toffoli layer run one after another, not together: the three blocks of a `|CCZ>` state
are consecutive, so the ports of the three window groups interleave and the scheduler, which compares
footprints as ranges, orders them. A layer is three windows' time, which is in the 1.376 s; so is the wait for
its states ([what is left in the addition](#one-step-at-the-paper-point)).

### The qubits

The windowed schedule holds more than the serial one, as on the cuts: a layer of windows over a register keeps
every port block of the layer at once. The serial listing peaks at 1,474,151 qubits (1,447,200 of them the 1,608
resident blocks with their measure qubits). With windows the coset preparations hold 5.6 million, the Hadamards
on the exponent wires 11.1 million, and one lookup with its addition 21,354,516: 14 times the serial peak, for
an addition 221 times shorter, and two million more than on 11 November (19,382,106), since the two windows of
a fix-up and a trip's readouts now run together. That unit reserves all 1,160 factories and 11,634,656 bits/µs of classical data,
twelve times the bandwidth the baseline machine states. The cat of the table's product, 40,980 qubits a round,
does not raise the peak, which is the addition's.

### The VM's verdict

The resource VM of this tree (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`), run as for the serial
listing: `--json --validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, one top-level statement at a time. Every report names the listing by
md5 (`2da98330b9d24ed5a658f478d0bb3958`).

| Piece | What | Verdict | Runtime bound at its end (ns) | Peak qubits | Classical data (bits/µs) | VM cpu (s) |
|---|---|---|---:|---:|---:|---:|
| 1 | first coset preparation | `RESOURCE_VALIDATED` | 8,155,652,791,930,000 | 5,590,540 | 3,702,668 | 36 |
| 2 | second coset preparation | `RESOURCE_VALIDATED` | 16,311,305,584,517,000 | 5,590,612 | 3,702,668 | 36 |
| 3 | Hadamards on the 3,029 exponent wires | `RESOURCE_VALIDATED` | 16,311,305,802,366,084 | 11,061,688 | 6,371,002 | 7 |
| 4 | `X(ctrlWire)` | `RESOURCE_VALIDATED` | 16,311,305,802,367,084 | 1,447,200 | 694,656 | 2 |
| 5 | the modular exponentiation: a loop over 303 pairs of multiplications, then a tail of no trip at 606 | **no verdict** for the loop: its walk was not run on this listing (on the listing of 10 November it was stopped after 113 cpu-minutes). The tail (`--inner 2`): `RESOURCE_VALIDATED` | 101,921,284,347,167,200 at the tail's end | | | |
| | one lookup with its addition and unlookup and the copies of the exponent's window, as a program of its own (`--root`) | `RESOURCE_VALIDATED` | 168,954,498,790 (its own span) | 21,354,516 | 11,634,656 | 315 |
| 6 | the inverse Fourier transform | `RESOURCE_VALIDATED` | 107,901,699,482,141,200 | 1,449,311 | 695,953 | 3,177 |
| 7 | the exponent measurement | `RESOURCE_VALIDATED` | 107,901,700,432,609,200 | 13,467,476 | 9,425,242 | 11 |
| 8 | the final measurement loop | `RESOURCE_VALIDATED` | 107,901,795,164,992,200 | 1,448,154 | 695,522 | 6 |

Receipts: [`Program/Pieces/`](Program/Pieces), one VM report per row. The lookup with its addition is also
validated as a cut of its own, without the copies of the window: [167,123,503,837 ns](#one-step-at-the-paper-point).

**What this establishes.** The VM has validated seven of the eight statements of the windowed listing against
every contract and the machine's capacities: allocation and release, exclusive use of every qubit by the
windows that run at once, the reservations. The program's end, 107,901,795,164,992,200 ns (1,248.9 days, 3.42
years), is the compiler's schedule for the exponentiation with VM verdicts before and after it; the serial
listing's end, 9,440,633,492,924,301,000 ns, stands the same way (VM verdicts on its statements 1 to 4, 7 and
8; receipts in [`Program/Reference/`](Program/Reference)).

**What it does not.** The exponentiation is 79.3% of the schedule, and the VM has not walked it. It has walked
the unit the statement repeats: the 418 steps of a multiply-add pass are that unit at shifted frames, a
multiplication is two passes, and the loop runs 303 pairs. The VM takes 5 minutes for one unit, so the
statement's 506,616 units are beyond this machine. What holds the units together in the listing (the loop over
the 418 steps of a pass, the loop over the pairs of multiplications) has the compiler's checks (C6 capacity on
every scheduled segment, K4 to K6) and not the VM's.

## The windowed stage against the serial stage

`window_trace SERIAL.qec WINDOWED.qec` ([what it compares](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage)).
The serial stage is the same source lowered with the same options less the window pass; a gadget with a window
must do the same measurements, preparations, frame updates and record reads on every logical qubit and outcome
as the gadget of that name there, in the same order wherever two of them share one, but for products and
frames of one Pauli letter on a qubit, which commute (the cut table write has an address's X frames after all
the products, where the serial stage has them between two). The script runs it on every windowed stage and
stops when a gadget differs.

On the step and the whole program of 12 November it first found three gadgets different. Two were the power
products, whose fresh blocks it named by the order of the measurements on the control they share, which the
cut changes: a block is now named by what it meets, not by that order. The third was the phase fix-up, a
gadget with windows that also calls gadgets with windows: the comparison had been reading two of a call's four
frame bases as arguments, and a callee with windows moves the bases of the calls after it. No stage before had
such a gadget. Both were defects of the comparison, not of the stage, and tests hold each.

| Stage | Gadgets with windows | Their logical operations | Verdict |
|---|---:|---:|---|
| The Toffoli layer (thickened and unthickened) | 1 | 576 | the same |
| The 8-bit adder (thickened and unthickened) | 8 | 1,134 | the same |
| The layer of 720 Toffolis | 1 | 34,560 | the same |
| The lookup cut, with its table write (12 November) | 7 | | the same |
| One step at the paper point (12 November) | 59 | 4,982,510 | the same |
| The whole program (10 November) | 121 | 1,704,381 | the same |
| The whole program (12 November) | 128 | 10,129,327 | the same |
| The whole program as first lowered (2026-11-10, before the fix) | 117 | | **52 differ**: 26 copies of `qclaPLevel` and 26 of `qclaCLevel`, each with a frame that reads record bands nothing writes |

## Scope

The certificate's checks are on the ideal circuit: every window measures exactly its listed products, keeps the
rest of the logical space and has complete frame corrections; the comparison with the serial stage says that
those products are the serial merges', each once, read by the same statements; C2 simulates every emitted row;
the VM validates the schedule against the machine's contracts. The obligations of the thickened windows are the hypotheses of
the paper's theorem for a phenomenological fault distance at an assumed code distance of 20; the theorem is
cited. Fault tolerance is not this study's question, and nothing here bounds circuit-level faults, names a
decoder or accounts for atom loss.
