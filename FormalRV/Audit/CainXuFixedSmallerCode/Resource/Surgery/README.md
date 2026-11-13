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

### The order of a layer's fix-ups, layers that overlap, and the release (13 November)

Three more changes: two in the Toffoli layers of the addition and of the lookup, one in the unlookup. Each is
an option, off unless named ([`data-first` and `source-stores`](../../../../../docs/design/QPPM_TO_QEC_PASSES.md),
[`frame-widths`](../../../../../docs/design/QEC_TO_SYS_PASSES.md)).

| What | As it was on 12 November | As it is | Option |
|---|---|---|---|
| The three fix-ups of a Toffoli | one after the other: the windows of a fix-up waited for the frame updates of the one before, and those for its measurements off the data, three logical cycles | the six windows of the three fix-ups follow the legs; the measurements off the data (the readouts of the three ports, and of each fix-up the two measurements between its ancillas and their readouts) are one loop after the last window; the frame updates end the layer | `data-first` (QEC) |
| A gadget that updates the frame of a wire whose label is computed (every layer of the adder, every level of the lookup) | a barrier of its caller: one after the other whatever they touch, and inside it each frame update after the other | a packed call, placed where the blocks it uses are free when it uses them: a layer's first 240 ms are the wait for its `|CCZ>` states, so it starts that much before the layer before it ends | `frame-widths`, with `call-windows` (System) |
| The release of the products of the address bits, after the phase fix-up: each trip turns a wire of its own, measures it into a source cell and fixes up a phase with the level's address bit | one loop, no window: its trips share the address bit, and `commuting-groups` refused a loop that stores into a source register | cut into the loops of its groups: the four products of a trip's own wires and the stored measurement are windows over the trips; the product with the shared address bit stays one trip after another | `source-stores` (QEC) |

**Why the order may change.** In a Toffoli every product and every frame update acts on a control by Z and on
the target by X, so on each wire of a trip they have one Pauli letter and commute; the measurements between a
fix-up's two ancillas act on those two blocks alone. The pass moves a group of a trip only past groups it
commutes with in that trip, and [the comparison with the serial stage](#the-windowed-stage-against-the-serial-stage)
takes the result as the serial stage's operations, since it reads a qubit's operations by runs of one letter.

**Why the layers were barriers.** A frame update on a wire whose label is computed is a call of a helper that
was passed the width of the record band it reads. The helper's classical traffic was then not a number, the
staged compiler reserves a unit of unknown demand at the machine's capacity, and a unit reserved at the
capacity is never placed beside anything. With `frame-widths` the helper is the one of its band's width.

**Why the release may be cut.** A trip stores into a cell of its own and every read of that register in the
loop, the guards of the trip's fix-up and its last frame update, is of that same cell; so a store commutes
with every other trip, and the trips' touches of the shared address bit are all Z. The register is a source
register because the phase fix-up before it reads the measured word through one; a release cut from the
program on its own has no store, and was already cut.

**A correction.** The note of 12 November said that two layers in a row could not overlap because their calls
use one ancilla frame, and that `call-windows` gained 72 ms of the 240. That was wrong. Each call has frames of
its own; the calls were barriers for the reason above, and `call-windows` alone shortens a layer by 90 ms
without letting two overlap.

### Five cuts

| Cut | Lowering | 10 November (ns) | 11 November (ns) | 12 November (ns) | Now (ns) | Peak qubits now |
|---|---|---:|---:|---:|---:|---:|
| A lookup of 8 words of 80 bits (`decodedQROMSegCoh(3, 80, ..)`) | serial | 14,524,759,000 | 11,437,943,000 | 11,437,943,000 | 10,043,312,000 | 28,334 |
| | with windows | 9,968,039,000 | 6,315,859,000 | 5,418,362,000 | **3,009,547,000** | 114,155 |
| A phase grid of 16 gates (`maskedPhaseParity(8, 2, 2, ..)`) | serial | 2,232,912,000 | 2,232,912,000 | 2,232,912,000 | 2,232,704,000 | 4,718 |
| | with windows | no window | 1,161,214,000 | 953,164,000 | **862,659,000** | 24,872 |
| A layer of 36 Toffolis on three blocks (`qclaInitG(36, 0, 36, 1, 72)`) | serial | | 22,653,072,000 | 22,653,072,000 | 18,866,520,000 | 16,056 |
| | with windows | | 1,083,345,000 | 783,826,000 | **486,014,000** | 490,077 |
| An addition of 8 bits, 14 Toffoli layers (`qclaInPlaceStd(8, 3)`) | serial | | | 31,574,286,000 | 26,240,713,000 | 34,101 |
| | with windows | | | 11,076,387,000 | **4,337,593,000** | 409,988 |
| An unlookup of 256 addresses of 8 bits (`cxUnlookup(8, 0, 1, 8, 9, 8, ..)`) | serial | | | 62,337,192,000 | 64,892,072,000 | 15,184 |
| | with windows | | | 18,202,174,000 | **9,748,676,000** | 296,890 |

Every row is `RESOURCE_VALIDATED` by the VM, the lookup, the grid and the unlookup with any table of that size
as input. `OLD=1`, `OLD=2` and `OLD=3` of the `lookup` step give the three older columns; their VM reports are
the `.before.`, `.nov11.` and `.nov12.` files of [`Lookup/`](Lookup). The serial rows change too, since the
serial stage is compiled with the same System options: its gadgets are packed calls as well (the unlookup's
serial schedule is 4% longer for it). The lookup has 43 windows of 19 shapes, all admitted, and 7 of its 7
gadgets with windows do their serial stage's operations, the table write among them; the grid has 13 windows of
9 shapes, the layer 12 of 6, the addition 60 of 36 and the unlookup 106 of 80 (86 of 73 on 12 November), and
their gadgets do (9 of 9 in the addition, 6 of 6 in the unlookup). In the lookup one address of the write is
33.7 ms as on 12 November (101.8 ms on 11 November, 440.4 ms before).

**What each change gives** (VM, ns; qubits in brackets):

| | 12 November | `data-first` alone | `frame-widths` and `call-windows` alone | Those three | With `source-stores` |
|---|---:|---:|---:|---:|---:|
| The layer of 36 Toffolis | 783,826,000 (411,120) | 526,238,000 (639,072) | 678,899,000 (489,790) | 486,014,000 (490,077) | the same |
| The addition of 8 bits | 11,076,387,000 (82,320) | 8,932,297,000 (129,960) | 5,916,711,000 (378,436) | 4,337,593,000 (409,988) | the same |
| The unlookup of 256 addresses | 18,202,174,000 (77,691) | | | 18,034,121,000 (296,890) | 9,748,676,000 (296,890) |

In the unlookup each release of an address half's products is 1.18 s where it was 5.32 s; the phase fix-up
before them (7.40 s: the two products, the grid, the measurements of the word) is unchanged by `source-stores`.

The qubits are the cost. In a layer the blocks of the three fix-ups are live together where they were live
one fix-up at a time. In the addition the VM's bound is the sum of the peaks of the layers in flight, and up to
three are: five times the qubits of 12 November for an addition 2.6 times shorter.

**Where a Toffoli layer's time is.** The layer of 36 took 1,083.3 ms on 11 November: 240 ms waiting for its 36
`|CCZ>` states, three windows of 42 ms one after the other for the three legs, three loops of port readouts
of 22.7 ms, and three fix-ups of 215 ms each. On 12 November, 783.8 ms: the two windows and the two
preparations of a fix-up together, and a trip's readouts. Now 486.0 ms:
- 240 ms is the wait for the states, which the layer before overlaps when layers follow one another;
- 176.8 ms are the nine windows, 35 ms each: the three legs one after another (the ports of a `|CCZ>` state
  alternate, [below](#one-step-at-the-paper-point)), the six windows of the fix-ups beside them and after them
  wherever their registers are free;
- 69.2 ms are the measurements off the data, three logical cycles (the measurement of `Z Z` and of `X X`
  between a fix-up's two ancillas, then their readouts), and the frame updates.

In the addition of 8 bits a layer starts 219 ms after the one before it, where it started 764 ms after.

### One step at the paper point

`cxLaRunwayAt` with the program's arguments: one lookup of 1,024 words of 2,048 bits, the addition of 2,086
bits and the unlookup, the unit the exponentiation repeats 506,616 times. Cut from the program and closed on
that call: 10,230 windows of 474 shapes in 2,081 statements (stage md5 `ba4f17433c17e519c793e02328cf91c6`),
every system admitted, and 61 of 61 gadgets with windows do their serial stage's operations (160,029 products;
4,983,976 operations of each stage compared, four million of them the frames of the table write). The listing
(229,015,155 bytes, md5 `54b9dae4b4344747f5f850f3c8baff7f`) is compiled as the whole program is, without the
checks of the finished listing.

**VM: `RESOURCE_VALIDATED`, 98,306,279,743 ns on 31,438,952 qubits**, against 167,123,503,837 ns on 21,355,092
qubits on 12 November, 286,244,154,837 ns on 19,382,682 qubits on 11 November and 13,591,250,526,790 ns for the
same unit in the listing of 10 November. Without `source-stores` the same step is 113,377,217,743 ns on the
same qubits (VM `RESOURCE_VALIDATED`; that listing is not kept).

| Part of the step (the listing's spans, s) | 10 November | 11 November | 12 November | Now |
|---|---:|---:|---:|---:|
| The copies of the address bits (`decQROMCopies`) | 1,960.4 | 5.63 | 5.63 | 2.81 |
| The ten levels of the address decode (`decQROMLevel`) | | 10.84 | 8.74 | 5.70 |
| The writing of the table (`decQROMWrite`) | 9,362.3 | 108.39 | 38.88 | 38.87 |
| The ten levels undone (`decQROMUnlevel`) | | 5.09 | 4.46 | 3.72 |
| The copies undone (`decQROMCopiesInv`) | 1,960.4 | 5.63 | 5.72 | 3.50 |
| **The lookup** (`decodedQROMSegCoh`) | 13,299.3 | 135.76 | 63.52 | **52.44** |
| **The addition** (`qclaRunwayAddC`) | 82.5 | 82.52 | 66.90 | **26.90** |
| The two power products of the address halves (`powerProduct`) | | | 10.67 | 6.78 |
| The phase grid (`maskedPhaseParity`) | | 12.11 | 8.73 | 7.84 |
| The release of the power products (`powerProductRelease`) | | | 16.57 | 3.70 |
| The power products and their release together | | 54.0 | 27.24 | 10.48 |
| **The unlookup** (`cxUnlookup`) | 207 | 67.97 | 36.70 | **18.96** |
| **The step** (`cxLaRunwayAt`) | 13,589 | 286.24 | 167.12 | **98.31** |

The listings of 10, 11 and 12 November are not kept, so their columns have the parts recorded then; the
unlookup of 10 November is the step less the lookup and the addition. In the last column a part is its
gadget's span, or the sum of its gadgets' spans, and parts overlap: the levels of the address decode add to
5.70 s and take less. A compile with the cat and the copy tree's clock only (`level-clocks`, which covers the
copies and not their undoing) gave a step of 2,462.9 s, VM `RESOURCE_VALIDATED`, with the phase grid at 142.9 s
and the copies undone still at 1,960.5 s.

**What the step costs now.** 31.4 million qubits where it was 21.4 million, and 20,490,228 bits/µs of
classical data where it was 11,634,656: the blocks of a layer's three fix-ups are live together, and the VM
counts the peaks of the layers in flight together.

**What is left in the lookup.** The write is 38.9 s, three quarters of the lookup and two fifths of the step: the
1,024 products one address after another, 33.8 ms each (20 rounds of the product at 0.756 ms, then 20 rounds of
the word's blocks at 0.891 ms), and 4.1 s of frames, two on each bit of each word. The products all act on the
word, so no two are measured at once; the paper's surgery measures one product of high weight on a block in a
logical cycle, which is 1,024 cycles for a table of this size, 18.2 s at this listing's round.

**What is left in the unlookup.** 19.0 s: the phase fix-up is 15.3 s of it (the two power products, 3.4 s
each, one after the other; the grid, 7.8 s) and the two releases 3.7 s. Without `source-stores` the releases
were 18.8 s, one trip after another at 263 ms each; cut, a release is 1.9 s.

**What is left in the addition.** 26.9 s for 86 layers of Toffolis. A layer lasts 0.36 to 0.66 s (1.02 s the
first, of 2,085 Toffolis, which waits for two batches of states) and starts 0.12 to 0.56 s after the one before
it.
- **The factories.** The machine has 1,160. The staged compiler places a call with its peak demand over its
  whole span, so two layers overlap only when their states together fit: a layer of 521 Toffolis beside one of
  260, not one of 1,042 beside one of 521. A phase of the carry tree is a call whose peak is its largest level,
  1,042 or 1,043 Toffolis, so the four phases follow one another, and the first level of each waits its 240 ms
  alone.
- **The legs.** The three legs of a layer run one after the other (3 × 35 ms), though they are on three
  registers: the three blocks of a `|CCZ>` state are consecutive, so the ports of the three windows alternate,
  and the scheduler reads the blocks of a loop as a range. The VM takes a loop's blocks into the frame around
  it as a range too, and its notes list bands that alternate among what it refuses without need
  ([its note on loops](../../../../../docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md)); a schedule with the three legs together was not tried
  on it. A magic state is one band of blocks, so the lanes of a fix-up's ancillas do not apply.
- **The measurements off the data.** The next layer's legs wait for this layer's frame updates, which wait
  69 ms for the measurements between each fix-up's two ancillas and their readouts.
- **A level of one Toffoli** (the last of a phase) is no loop and gets no window: 0.52 to 0.66 s.
- **The depth.** The adder has 86 Toffoli layers where Draper's pairing of the carry tree's phases gives about
  44. Written with the two levels of a pair in one trip (the pass `interleave-carry`; tried by hand on the
  addition of 8 bits), the time is the same: the two levels act on different wires of the same blocks, and
  read the same wires of the second register as controls, so each waits for the other's windows and frame
  updates as before. Running them together needs the two levels in one gadget with their windows merged or
  interleaved, which nothing here does.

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

The figures are of 13 November, with [the table lookup, the fix-ups and the release lowered as above](#the-table-lookup).
Three earlier listings are replaced: that of 10 November (md5 `4264690e662ee81a6d2f2a1507a52602`, 218.9 years;
the `OLD=1` of the `lookup` step has its lowering options), that of 11 November (md5
`440a33dd09aee5662fc09da1c897c295`, 1,947.5 days; `OLD=2`) and that of 12 November (md5
`2da98330b9d24ed5a658f478d0bb3958`, 1,248.9 days; `OLD=3`).

| Step of the chain | Result on the whole program, unthickened windows |
|---|---|
| `.prog` to `.qppm` | the installed logical stage (the baseline's) |
| `.qppm` to `.qec` with windows | **24,594 windows of 492 shapes** carrying 356,984 products, written as 4,407 statements (a run of blocks is one loop) in 130 of the stage's 249 gadgets (231 of them copies specialized to their arguments). 17,659,652 bytes, md5 `9df8c44d32508437531ee3329cad2488` |
| Surgery certificate | **the stage's statements admitted, 492 of 492 window systems admitted** |
| The windowed stage against the serial one | **130 of 130 gadgets with windows do their serial stage's operations**, 10,130,793 of them on 1,622,535 logical qubits, outcomes and source cells; 8.4 million are the frames of the two copies of the table write (serial stage: the same options less the window pass, md5 `1fedaf22951906ba8ba7277dea5a6e55`, as on 11 November) |
| `.qec` to `.sysprog` (staged compiler) | 3,394 s, a heap of 9 GB: **a listing of 762 units**, 323,131,165 bytes, 3,716,123 lines, md5 `0722c337730e9710b285bcac5dcd43b9`. 864 helper checks and 9,630 merges match `LP36`; **254,672 emitted rows of 494 round units measure their signed merged rows** (C2); the two copies of the table write that run are simulated at their first 80 bits and their 1,638,400 contacts read against the declared rows; 119,180 scheduled segments within every machine service (C6 capacity); P4, P5 and P6 keep the operations of every unit (2,286 comparisons). The compiler's checks of the finished listing (K6 on the listing, C6 spans and trips, L1, L2) and its allocation check (C5) are **not run**: see below |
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
7. **Layers that are packed calls** (13 November). With `frame-widths` and `call-windows` the scheduler's part of
   the compile is 51 minutes, and at the collector's setting used until then (a space overhead of 80) the
   compile was stopped at 17 GB while it wrote the listing. At an overhead of 40 (`OCAMLRUNPARAM=s=8M,o=40`,
   the default of `full-compile` now) its heap stays at 9 GB and the scheduler is no slower.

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
(`STAGE=reference`; listing md5 `3227a708ead41af0d5db8ef6a9a8ac45`, 37,854,029 bytes).

| | Serial | With windows | Ratio |
|---|---:|---:|---:|
| A layer of 2,085 Toffolis (`qclaInitG`) | 1,092.69 s | 1.024 s | 1,067 |
| A layer of 2,086 CNOTs (`qclaInitP`) | 159.73 s | 0.115 s | 1,387 |
| The carry tree (`qclaCarry`: four phases of 11 levels) | 4,803.5 s | 12.27 s | 391 |
| **An addition of 2,086 bits** (`qclaInPlace`) | 12,431.0 s (3.5 h) | **26.9 s** | **462** |
| The table lookup before it (`decodedQROMSegCoh`, 1,024 entries of 2,048 bits) | 4,878.1 s | 52.4 s | 93 |
| The unlookup after it (`cxUnlookup`) | 450.9 s | 19.0 s | 24 |
| One lookup, addition and unlookup (`cxLaRunwayAt`) | 17,760.0 s (4.9 h) | 98.3 s | 181 |
| A pass of a multiplication (418 of those, with the copies of the exponent's window) | 7,424,346 s | 41,753 s | 178 |
| **The whole program** | **9,015,520,722,685,142,000 ns (285.7 years)** | **67,821,138,683,127,688 ns (785.0 days, 2.15 years)** | **133** |

The windowed column's parts of a step are those of [the step as a cut](#one-step-at-the-paper-point), the
same units. Both columns are of 13 November: the serial stage is the text of 11 November, compiled again with
the System options of the windowed one, under which its gadgets are packed calls too (285.7 years where its
listing of 11 November had 299.2; its addition is shorter, 12,431 s for 14,758 s, and its lookup longer,
4,878 s for 3,276 s).

| The windowed program | 10 November | 11 November | 12 November | 13 November |
|---|---:|---:|---:|---:|
| One step (s) | 13,591 | 286.2 | 167.1 | 98.3 |
| The program | 218.9 years | 1,947.5 days | 1,248.9 days | 785.0 days |
| Against its serial reference | 2.18 | 56 | 87 | 133 |

On 10 November the lookup was 97.9% of a windowed step and was scheduled the same way in both columns. On 11
November the lookup's product went through a cat and its copy tree and phase grid into windows; on 12 November
the table write was cut and a fix-up's ancillas put in lanes; on 13 November a layer's fix-ups stopped waiting
for one another, the layers became packed calls, and the release was cut.

**What the program's 785.0 days are.** 585.8 days the exponentiation (506,616 steps of 99.9 s with the copies
of the exponent's window), 133.3 days the two coset preparations, 65.9 days the inverse Fourier transform and
the rest. The coset preparations are 2,086 controlled additions of a constant each, 45 minutes an addition: a
ripple-carry adder (`relocAdder`, 1.11 s a bit, 2,309 s), which has no layer of Toffolis to put in a window,
between two fan-outs of the control over the register (`cPrepMasked`). They are the same with and without
windows (66.67 days each in both listings; 94.4 days in the listings of 12 November, before their gadgets were
packed calls), and with the transform they are a quarter of the program.

The three legs of a Toffoli layer run one after another, not together: the three blocks of a `|CCZ>` state
are consecutive, so the ports of the three window groups interleave and the scheduler, which compares
footprints as ranges, orders them. A layer is three windows' time for its legs, which is in the 1.024 s; so
are two waits for its states, since 2,085 Toffolis need two batches of the 1,160 factories
([what is left in the addition](#one-step-at-the-paper-point)).

### The qubits

The serial listing peaks at 1,474,151 qubits, 1,447,200 of them the 1,608 resident blocks with their measure
qubits (468 and 432 a block). With windows the coset preparations hold 9.9 million, the Hadamards on the
exponent wires 13.3 million, the exponent measurement 13.6 million, and one lookup with its addition
31,440,282: 21 times the serial peak, for an addition 462 times shorter. On 11 November that unit held 19.4
million and on 12 November 21.4 million. It reserves all 1,160 factories and 20,490,210 bits/µs of classical
data, twenty times the bandwidth the baseline machine states. The cat of the table's product, 40,980 qubits a
round, does not raise the peak, which is the addition's: its largest layer has 2,085 Toffolis.

| What the peak is made of | Qubits | |
|---|---:|---|
| The resident blocks | 1,447,200 | 1,608 blocks for the program's 57,865 wires: the code's rate, 36 logical qubits in 468 |
| The ancilla blocks of the layer | 16,888,500 | nine blocks a Toffoli, 900 qubits each with their measure qubits: three for its `|CCZ>` state and two for each of its three fix-ups. One logical qubit of a block's 36 is used |
| The rest | about 13.1 million | the windows' ancilla systems and their extraction qubits, the cat states of the measurements off the data, and the layers in flight beside this one. On the layer of 36 Toffolis, which runs alone, it is 5,413 qubits a Toffoli |

The second row is how this lowering places an ancilla, not what the code asks: a magic state is delivered on
three blocks (`factory_ccz`, 1,404 output qubits) and a fix-up's ancilla is a fresh block, since a window here
joins a label of a data block to label 0 of a port block, one port block for each product
([a window over several blocks](../../../../../docs/design/CANONICAL_LP_SURGERY.md#a-window-over-several-blocks)).
With 36 ancillas to a block the row would be 36 times smaller. That needs a window between the labels of a
data block and several labels of one port block, and a state delivered into labels; neither is built here.
The Cain–Xu paper's estimate for the whole machine is about 102,000 atoms.

Since 13 November the three fix-ups of a Toffoli hold their blocks together (six of the nine), and the VM
counts the peaks of the layers in flight together: that is the step from 21.4 to 31.4 million.

### The VM's verdict

The resource VM of this tree (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`), run as for the serial
listing: `--json --validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, one top-level statement at a time. Every report names the listing by
md5 (`0722c337730e9710b285bcac5dcd43b9`).

| Piece | What | Verdict | Runtime bound at its end (ns) | Peak qubits | Classical data (bits/µs) | VM cpu (s) |
|---|---|---|---:|---:|---:|---:|
| 1 | first coset preparation | `RESOURCE_VALIDATED` | 5,759,863,009,586,000 | 9,860,160 | 6,834,250 | 67 |
| 2 | second coset preparation | `RESOURCE_VALIDATED` | 11,519,725,961,910,000 | 9,861,312 | 6,834,250 | 67 |
| 3 | Hadamards on the 3,029 exponent wires | `RESOURCE_VALIDATED` | 11,519,726,146,560,000 | 13,257,731 | 7,768,580 | 9 |
| 4 | `X(ctrlWire)` | `RESOURCE_VALIDATED` | 11,519,726,146,561,000 | 1,447,200 | 694,656 | 3 |
| 5 | the modular exponentiation: a loop over 303 pairs of multiplications, then a tail of no trip at 606 | **no verdict** for the loop: its walk was not run on this listing (on the listing of 10 November it was stopped after 113 cpu-minutes). The tail (`--inner 2`): `RESOURCE_VALIDATED` | 62,129,692,220,256,688 at the tail's end | | | |
| | one lookup with its addition and unlookup and the copies of the exponent's window, as a program of its own (`--root`) | `RESOURCE_VALIDATED` | 99,886,901,743 (its own span) | 31,440,282 | 20,490,210 | 364 |
| 6 | the inverse Fourier transform | `RESOURCE_VALIDATED` | 67,821,043,030,397,688 | 1,452,184 | 697,248 | 3,215 |
| 7 | the exponent measurement | `RESOURCE_VALIDATED` | 67,821,043,950,744,688 | 13,649,934 | 9,602,322 | 16 |
| 8 | the final measurement loop | `RESOURCE_VALIDATED` | 67,821,138,683,127,688 | 1,448,154 | 695,526 | 8 |

Receipts: [`Program/Pieces/`](Program/Pieces), one VM report per row. The lookup with its addition is also
validated as a cut of its own, without the copies of the window: [98,306,279,743 ns](#one-step-at-the-paper-point).

**What this establishes.** The VM has validated seven of the eight statements of the windowed listing against
every contract and the machine's capacities: allocation and release, exclusive use of every qubit by the
windows that run at once, the reservations. The program's end, 67,821,138,683,127,688 ns (785.0 days, 2.15
years), is the compiler's schedule for the exponentiation with VM verdicts before and after it; the serial
listing's end, 9,015,520,722,685,142,000 ns, stands the same way (VM verdicts on its statements 1 to 4, 7 and
8; receipts in [`Program/Reference/`](Program/Reference)).

**What it does not.** The exponentiation is 74.6% of the schedule, and the VM has not walked it. It has walked
the unit the statement repeats: the 418 steps of a multiply-add pass are that unit at shifted frames, a
multiplication is two passes, and the loop runs 303 pairs. The VM takes 6 minutes for one unit, so the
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
