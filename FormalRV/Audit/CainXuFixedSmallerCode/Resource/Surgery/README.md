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

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT lookup`, `.. modexp` and `.. step`. Receipts in [`Lookup/`](Lookup).

In the windowed listing of 10 November the table lookup was 97.9% of a step, and none of it was a layer of
Toffolis ([what the windows changed then](#what-the-windows-change)). Three of its parts are lowered another
way since 11 November. Each is an option of the compiler, off unless named; the baseline's program is unchanged.

| Part of a lookup | As it was | As it is | Option |
|---|---|---|---|
| The writing of the table: for each address, one product of X on an ancilla and on the set bits of a 2,048-bit word | measured through one check qubit a round, one `fanLadderX` call a bit: 452.6 ms a round | measured through a cat state, a cat qubit for every site of every bit: the bits of one label in one gate layer, the 36 labels in 15 layers a round | `cat-labels` (System), `literal-families` (QEC) |
| The copies of the address bits to their 1,023 lines, and back | 1,023 controlled-NOTs one at a time (97 s), in a loop nest scheduled at its largest level (1,960 s) | the nest written out level by level: the copies of a level are windows | `unroll-levels` (QEC) |
| The phase grid of the unlookup: 1,024 controlled-Z gates, each taken or not by a parity of the measured word | one after another, 139.6 ms each | the grid written out layer by layer: the two products of a gate with its ports are windows over the 32 gates of a layer | `unroll-levels` (QEC) |

The cat is not the paper's gadget for a product of high weight. That is the extractor, an ancilla graph on a
block that measures any product of its logical operators, joined over blocks by bridges. A round of the table's
product through the cat holds a cat of 40,980 qubits and couples each to one data qubit, which is not fault
tolerant. Since 13 November the product is measured through the extractor
([below](#the-table-write-through-the-extractor-the-base-address-and-what-a-span-reads-13-november-second-batch));
the windows of the other two rows are the paper's surgery, unthickened as in the whole program.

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

### The table write through the extractor, the base address, and what a span reads (13 November, second batch)

Five more changes, each an option that is off unless named
([`extractors` and `bit-slots`](../../../../../docs/design/QEC_TO_SYS_PASSES.md),
[`literal-base`, `magic-chunks` and the carry tree's paired levels](../../../../../docs/design/QPPM_TO_QEC_PASSES.md),
[the extractor](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-extractor)).

| What | As it was | As it is | Option |
|---|---|---|---|
| The product of the table write, X on an ancilla and on the set bits of a word | through a cat state, a stand-in | through the code's canonical extractor: on each block of the word 108 vertex checks, 360 edge qubits and 360 flux checks, the blocks in a chain joined by one bridge qubit each; a site of a logical is connected when the table has its bit; after 20 rounds the edges are read and each logical of the word gets its correction | `extractors` (System) |
| The carry tree of the addition | four sweeps over its levels | two: a level of the carries beside the next level of the propagates, the levels of the last sweep beside those of the uncomputation | `interleave-carry` (QPPM; the pass existed and was refused with `--closed-program`) |
| The wire of a frame update | `LogicData[(rv_database + w)/36][..]`, the base a formal: the scheduler knew no block of a gadget's frame updates, and a call on other blocks waited for them | written without the base, since every call passes 0 | `literal-base` (QEC) |
| A layer of more Toffolis than the machine has factories | one loop: the blocks of every trip are requested when the layer starts and released when it ends | loops of at most 1,160 trips; a patch is requested at its first use, a state when its consumer runs, and each is released at its last use | `magic-chunks` (QEC); `late-prep`, `late-holders`, `prompt-releases` (System) |
| The span of an operation under a table bit | the bit times its slot: in a write of 16-bit words a loop over the addresses had a step that reads the table, and so had every loop above it | the slot, whatever the bit: no step, span or time stamp reads the table | `bit-slots` (System) |

**The extractor.** It is built from the code's declaration and the size of its lift by the paper's definition
(`Lp_extractor.build`), certified (its flux rows are cycles of full rank, and the merged code has the product
and keeps every other logical at no label, every label and each label alone), and the staged compiler simulates
the statements it emits at four patterns of the table: the outcome is the product, every other logical of the
word is kept, and the checks are as the readouts leave them. Three things are not the paper's, and
[the design note](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-extractor) lists them: a check is
matched to the edges of a path from its first qubit, up to four edges where the paper's lighter matching has
two; the flux checks are 360 in 10 orbits where the paper counts 324, its cycles not being listed; and there is
no thickening against measurement errors, as for the windows. An address of the write is 20.5 ms where it was
33.7: 20 rounds of the merged code at 0.891 ms, a decode chain of 2.2 ms and the corrections, where the cat took
20 rounds of its own and then 20 of the word's blocks.

**The paired levels.** `interleave-carry` writes level u of the propagates beside level u - 1 of the carries.
The two act on different wires, and since `literal-base` the scheduler sees their blocks. They run together
where they are on different blocks: in an addition of 144 bits the first three pairs do, and the addition is
10.27 s where it was 15.47 s (VM `RESOURCE_VALIDATED`; 13.76 s with the paired levels alone, 13.13 s without
the base alone). In an addition of 100 bits no pair does, and none in the program's of 2,086: the regions of
two levels meet inside a block (level s of the propagates is `n/2^s` wires, placed after the level before it,
and the program's three registers start at wires 4,173, 8,346 and 10,433), the pair shares that block (the
scheduler's footprints of the two levels of the 100-bit addition are blocks 2 to 8 and 8 to 10), and one level
follows the other as before. Two windows of two gadgets on
one block at once would be one window with the products of both, which the pass does not form. The 86 layers
of the program's addition are therefore still 86 in a row.

**The base address.** A gadget with windows was already written without `rv_database` in its merges
(`literal-families`); its frame updates kept it. Without it a layer's wait for its states overlaps the layer
before on other blocks too, and the lookup's levels gain as well.

**The layers in loops.** On a machine of 12 factories a layer of 36 Toffolis is 1,186,014,000 ns on 490,077
qubits as one loop (it waits three factory periods, then runs its windows) and 924,014,000 ns on 215,964 qubits
in three loops of 12 with the three System options: the first loop's windows run while the later states are
made, and a loop's blocks are released when it ends. At 1,160 factories a layer of 36 is one loop, and the three
options alone take its peak from 490,077 to 435,378 qubits; the largest layer of the program's addition, 2,085
Toffolis, is two loops.

**What a span reads.** The VM is given the table by its bounds, any table of its size. It charges a trip count
that reads the table at its maximum, and refuses a table read in a step of more than 64 combinations of bits,
in a period or in a time stamp. In [a small exponentiation](#the-vms-verdict), with words of 16 bits, the loops
over the steps of a multiplication had the table bits of a whole lookup in their steps. At the paper point
they had not: the write of a 2,048-bit word is loops over the word's bits, the bit's position in an exponent,
which were periods already, and the listing of [the step](#one-step-at-the-paper-point) is byte for byte the
same with and without the option.

### A fix-up under its outcome, its ancilla in a shared block, and two levels side by side (14 November)

Six more options, each off unless named
([`pair-levels`, `joint-windows`, `masked-fixups`, `shared-ports` and `trip-outcomes`](../../../../../docs/design/QPPM_TO_QEC_PASSES.md),
[products under selectors and `parity-hulls`](../../../../../docs/design/QEC_TO_SYS_PASSES.md),
[the window whose products are under selectors](../../../../../docs/design/CANONICAL_LP_SURGERY.md#a-window-whose-products-are-under-selectors)).

| What | As it was | As it is | Option |
|---|---|---|---|
| A fix-up of a Toffoli | two ancillas, each in a block of its own: two products with the data whatever the outcome, then a Bell measurement of the two when the fix-up is needed (`uniform-fixups`, a form of ours) | as the paper describes it: one ancilla, its two products with the data measured when the outcome that selects the fix-up is 1 and left out when it is 0 | `masked-fixups` (QEC), without `uniform-fixups` |
| The window of those products | none: a window measures a fixed set, so a set chosen by outcomes kept its merges one trip after another | the window of every trip's product on the block, each product under its trip's outcome as a record selector; left out, the checks at its information vertices are not measured | `masked-fixups`; the surgery certificate's A-T7; in the staged compiler the preparation of those checks' qubits under the record |
| The ancilla of a fix-up | one logical qubit of a block of 36 | a label of a block that the trips of an interval share; a window of a data block has those blocks as ports, a product on each label; the readouts of a block's labels are one window | `shared-ports` (QEC) |
| A fix-up under a stored outcome (the release of a power product in the unlookup) | under its guard, one trip after another | its two products under the source cell as a selector, in windows like the others | `masked-fixups` |
| A product on one wire at every trip (the address bit a level of the unlookup shares) | no window: merges, one trip after another | a loop of windows of that one product, a trip a window | `masked-fixups` |
| The outcome bits of a product group | a band a window: a loop that reads them was cut at the windows' ends, and a selector was one form only inside a window | one band in trip order | `trip-outcomes` (QEC) |
| The two levels of a trip of the carry tree | two calls, one after the other when they share a block | one gadget with the two loops side by side, their windows on a shared block one window | `pair-levels` (QPPM), `joint-windows` (QEC) |
| A record parity over a run of syndrome bits | read as every record of its form: the readout windows of the shared blocks ran one after another | read as that run | `parity-hulls` (System) |

**The fix-up.** Cain and Xu run the fix-ups of a Toffoli layer as layers of ZZ and ZX measurements on up to 3P
ancilla logical qubits, each fix-up measured when an outcome of the layer says so. Until now this study ran
another form, in which the measurements with the data do not depend on the outcome, because a window measures
the set of products it was built for. The window is now built for every trip's product, and a product is left
out by not measuring the checks at the information vertices of its labels: what remains is the paper's window
for the other products, with ancilla that stays in its initial state
([the construction](../../../../../docs/design/CANONICAL_LP_SURGERY.md#a-window-whose-products-are-under-selectors)).
Neither paper constructs this; the certificate checks what it needs of each system, the staged compiler checks
each round unit with every selected check measured, with none and at four draws, and the comparison with the
serial stage reads a product under a selector as the serial stage's merge under its guard. A selected product
in a thickened window is not built.

**The ancillas.** A layer of 36 Toffolis had 216 ancilla blocks for its fix-ups, of which one logical qubit of 36
was used. It has 5: the trips whose two products are on the same two data blocks share a block. The three
blocks of each `|CCZ>` state are as they were (108 for the layer): a state delivered into three labels of one
block is a state injection, which is not built.

**The unlookup.** With the fix-up under its outcome alone the unlookup of 256 addresses was slower, 11.81 s
for 8.63 s: three things in it had no window, and a unit with a product under a selector outside every window
is written with its guards as they were. (1) The Toffolis of a level of the power products share an address
bit, and a product on that bit at every trip is no window of a block. It is now a loop of windows of that one
product, a trip a window, each with its trip's port. (2) The third fix-up of such a Toffoli is selected by the
outcome of that leg, which was a serial merge's two bits; as a window a trip the leg has one outcome bit a
trip. (3) The release of a power product does its CZ under a cell of the source register, where an earlier
measurement of the same trip stored its outcome; a selector may now be such a cell. Where spreading every
guard of a unit still leaves a selected product outside a window, each guard is tried alone and those that
work are spread together. The unlookup is 5,344,398,000 ns on 101,286 qubits (8,634,511,000 ns on 169,716
with the recipe of 13 November): its phase fix-up 3.97 s where it was 6.64 s, each release 0.64 to 0.74 s
where it was 0.94 to 1.05 s.

**What it gives** (VM `0a2ebfcc`, `RESOURCE_VALIDATED`, unthickened windows):

| | The recipe of 13 November | A fix-up under its outcome | and its ancilla in a shared block | with `parity-hulls` |
|---|---:|---:|---:|---:|
| A layer of 36 Toffolis, ns | 484,942,000 | 591,687,000 | 451,994,000 | 425,666,000 |
| its peak qubits | 435,378 | 273,492 | 172,296 | 172,296 |
| A layer of 120 Toffolis, ns | 527,440,000 | | 629,755,000 | 435,293,000 |
| its peak qubits | 1,449,180 | | 537,600 | 537,600 |

(The second column was measured before the order of a trip's groups read a product under a selector, the
third after: the fix-ups' windows then run beside one another and before the frame updates of the fix-up
before, as the two-ancilla form's do.) The fix-ups wait for the outcomes that select them, which the
two-ancilla form did not; they are then three windows deep where the nine windows of that form were five.

**Two levels side by side.** The pair of a trip of the carry tree is one gadget, its two loops written piece by
piece side by side; where both have a window on one block that is not in a run of blocks, the two are one
window with the products of both (in the program's addition: where the regions of two levels of the
propagates meet, and where the carry register ends and the propagates begin). An addition of 32 bits is
6,398,437,000 ns where it was 7,386,169,000; of 144 bits 9,671,487,000 ns where it was 10,265,318,000 (with the
two-ancilla fix-ups; VM `RESOURCE_VALIDATED`). A pair spans what its longer level does. The first pair of the
program's addition (1,043 and 521 Toffolis) asks for more states than the machine has factories and is left as
it was; and two pairs in a row overlap, as two layers did, only when their states together are within the
factories.

### Five cuts

| Cut | Lowering | 10 November (ns) | 11 November (ns) | 12 November (ns) | 13 November, the cat (ns) | 13 November, the extractor (ns) | Now (ns) | Peak qubits now |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| A lookup of 8 words of 80 bits (`decodedQROMSegCoh(3, 80, ..)`) | serial | 14,524,759,000 | 11,437,943,000 | 11,437,943,000 | 10,043,312,000 | 10,034,208,000 | 8,565,836,000 | 17,391 |
| | with windows | 9,968,039,000 | 6,315,859,000 | 5,418,362,000 | 3,009,547,000 | 2,759,115,000 | **2,389,458,000** | 59,367 |
| A phase grid of 16 gates (`maskedPhaseParity(8, 2, 2, ..)`) | serial | 2,232,912,000 | 2,232,912,000 | 2,232,912,000 | 2,232,704,000 | 2,232,704,000 | 1,511,920,000 | 3,609 |
| | with windows | no window | 1,161,214,000 | 953,164,000 | 862,659,000 | 820,555,000 | **322,847,000** | 11,072 |
| A layer of 36 Toffolis on three blocks (`qclaInitG(36, 0, 36, 1, 72)`) | serial | | 22,653,072,000 | 22,653,072,000 | 18,866,520,000 | 18,866,520,000 | 11,641,408,000 | 15,210 |
| | with windows | | 1,083,345,000 | 783,826,000 | 486,014,000 | 484,942,000 | **425,666,000** | 172,296 |
| An addition of 8 bits, 14 Toffoli layers (`qclaInPlaceStd(8, 3)`) | serial | | | 31,574,286,000 | 26,240,713,000 | 26,240,713,000 | 18,662,521,304 | 19,215 |
| | with windows | | | 11,076,387,000 | 4,337,593,000 | 4,337,593,000 | **3,523,337,000** | 138,911 |
| An unlookup of 256 addresses of 8 bits (`cxUnlookup(8, 0, 1, 8, 9, 8, ..)`) | serial | | | 62,337,192,000 | 64,892,072,000 | 64,670,083,000 | 44,715,345,000 | 9,794 |
| | with windows | | | 18,202,174,000 | 9,748,676,000 | 8,634,511,000 | **5,344,398,000** | 101,286 |

Every row is `RESOURCE_VALIDATED` by the VM, the lookup, the grid and the unlookup with any table of that size
as input, and every listing of the last column passed the checks of the finished listing. `OLD=1` to `OLD=4`
and `OLD=6` of the `lookup` step give the five older columns; their VM reports are the `.before.`, `.nov11.`,
`.nov12.`, `.cat.` and `.nov13.` files of [`Lookup/`](Lookup) (`OLD=5` is the recipe of the cat column with
`extractors` alone: the lookup at 2,901,949,000 ns on 114,155 qubits). With the tools of 14 November `OLD=6`
gives the ten VM reports of the column before the last again, the same but for the path and the cpu time.
The serial rows change too: the serial stage has the same lowering less the window pass, so the last
column's has a fix-up under its outcome with one ancilla, where the columns before had the two-ancilla form
measured whatever the outcome; and it is compiled with the same System options.
The lookup has 63 windows of 29 shapes, all admitted, and 7 of its 7 gadgets with windows do their serial
stage's operations, the table write among them; the grid has 27 windows of 15 shapes, the layer 17 of 11, the
addition 57 of 39 and the unlookup 278 of 144 in 214 statements, and their gadgets do (7 of 7 in the addition,
6 of 6 in the unlookup). A readout of a shared block is a window of its own, which is most of the new
windows. The grid's gates are the same fix-up, a CZ under a bit that is a parity of the measured word: each
is its two products under that bit and a shared readout, where it was two products measured whatever the
bit, then the measurements between its two ancillas and their readouts. The addition of 8 bits has every
register in one block: its paired levels share it. Against the column before, the qubits of a cut fall by 30
to 60 per cent.

**What each change of the first batch of 13 November gave** (VM, ns; qubits in brackets):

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
that call: 14,358 windows of 889 shapes in 7,793 statements (stage md5 `432222c8a7f084d96c02aec76fb08acb`),
every system admitted, and 51 of 51 gadgets with windows do their serial stage's operations (184,833 products;
4,633,336 operations of each stage compared, four million of them the frames of the table write). The listing
(409,226,103 bytes, md5 `bfa573ef7723937965471f93a10a584c`) is compiled as the whole program is, without the
checks of the finished listing; the compile takes about two and a half hours where it took 20 minutes
(5,324 of the statements are the readouts of shared blocks, a window each, and there are 1,140 round units).

**VM: `RESOURCE_VALIDATED`, 65,537,135,000 ns on 9,341,737 qubits**, against 73,942,249,047 ns on 23,025,530
qubits with the recipe of 13 November (the extractor), 98,306,279,743 ns on 31,438,952 qubits with the cat
(the first batch of 13 November), 167,123,503,837 ns on 21,355,092 qubits on 12 November, 286,244,154,837 ns
on 19,382,682 qubits on 11 November and 13,591,250,526,790 ns for the same unit in the listing of 10
November. With `extractors` alone the step is 84,831,349,743 ns on 31,438,952 qubits, and without
`source-stores` (the cat) 113,377,217,743 ns; with the paired levels and their joint windows on the recipe of
13 November, the two-ancilla fix-ups kept, 69,071,467,047 ns on 23,025,530 qubits (VM `RESOURCE_VALIDATED`
all three; those listings are not kept).

| Part of the step (the listing's spans, s) | 10 November | 11 November | 12 November | 13 November, the cat | 13 November, the extractor | Now |
|---|---:|---:|---:|---:|---:|---:|
| The copies of the address bits (`decQROMCopies`) | 1,960.4 | 5.63 | 5.63 | 2.81 | 1.53 | 1.25 |
| The ten levels of the address decode (`decQROMLevel`) | | 10.84 | 8.74 | 5.70 | 5.68 | 5.00 |
| The writing of the table (`decQROMWrite`) | 9,362.3 | 108.39 | 38.88 | 38.87 | 25.36 | 25.34 |
| The ten levels undone (`decQROMUnlevel`) | | 5.09 | 4.46 | 3.72 | 3.66 | 2.50 |
| The copies undone (`decQROMCopiesInv`) | 1,960.4 | 5.63 | 5.72 | 3.50 | 0.95 | 0.89 |
| **The lookup** (`decodedQROMSegCoh`) | 13,299.3 | 135.76 | 63.52 | 52.44 | 34.71 | **32.51** |
| **The addition** (`qclaRunwayAddC`) | 82.5 | 82.52 | 66.90 | 26.90 | 22.55 | **23.35** |
| The two power products of the address halves (`powerProduct`) | | | 10.67 | 6.78 | 5.18 | 4.31 |
| The phase grid (`maskedPhaseParity`) | | 12.11 | 8.73 | 7.84 | 7.82 | 3.30 |
| The release of the power products (`powerProductRelease`) | | | 16.57 | 3.70 | 3.04 | 2.08 |
| The power products and their release together | | 54.0 | 27.24 | 10.48 | 8.22 | 6.39 |
| **The unlookup** (`cxUnlookup`) | 207 | 67.97 | 36.70 | 18.96 | 16.68 | **9.68** |
| **The step** (`cxLaRunwayAt`) | 13,589 | 286.24 | 167.12 | 98.31 | 73.94 | **65.54** |

The listings before the last are not kept, so their columns have the parts recorded
then; the unlookup of 10 November is the step less the lookup and the addition. In the last two columns a part
is its gadget's span, or the sum of its gadgets' spans, and parts overlap: the levels of the address decode
add to 5.00 s and take 2.84 s. A compile with the cat and the copy tree's clock only (`level-clocks`, which covers the
copies and not their undoing) gave a step of 2,462.9 s, VM `RESOURCE_VALIDATED`, with the phase grid at 142.9 s
and the copies undone still at 1,960.5 s.

**What the step costs now.** 9.3 million qubits where it was 23.0 million on 13 November and 31.4 million
before, and 6,872,783 bits/µs of classical data where it was 15,100,460 and 20,490,228. On 13 November a layer
of 2,085 Toffolis became two loops, of 1,160 and of 925, each holding its blocks from their first use to their
last. Now a fix-up has one ancilla, a label of a block that the trips of an interval share (up to 36), where
it had two blocks of its own: a Toffoli holds the three blocks of its `|CCZ>` state and a share of the
fix-ups' blocks, where it held nine blocks. The VM still counts the peaks of the layers in flight together.

**The time against the qubits.** The addition is the one part that is slower, 23.35 s for 22.55 s: a carry
tree is 10.87 s where it was 11.37 s, and 9.31 s with the paired levels and their joint windows on the
two-ancilla fix-ups. A fix-up under its outcome waits for the outcome, and a layer's fix-ups are then three
windows deep after its legs; the two-ancilla form measures with the data whatever the outcome, beside the
legs. So in the addition the recipe of this column gives up 2.9 s (20.46 s with the two-ancilla form and the
joint windows) for the qubits, 9.3 million where that form has 23.0 million. The step is shorter all the
same, 65.54 s for that form's 69.07 s: the unlookup's phase grid and its release are fix-ups under outcomes,
which are windows only as selected products, and its power products need a window a trip.

**What is left in the lookup.** The write is 25.4 s, three quarters of the lookup and a third of the step: the
1,024 products one address after another, 24.8 ms each (20 rounds of the word's 59 blocks merged with their
extractors, the readout of the edges, the decodes and the corrections), where the cat took 33.8 ms. The
products all act on the word, so no two are measured at once; the paper's surgery measures one product of high
weight on a block in a logical cycle, which is 1,024 cycles for a table of this size, 18.2 s at this listing's
round. The copies of the address bits and their undoing are 2.5 s where they were 6.3 s.

**What is left in the unlookup.** 9.7 s: the phase fix-up is 7.6 s of it (the two power products, 2.1 s
each, one after the other; the grid, 3.3 s) and the two releases 2.1 s.

**What is left in the addition.** 23.4 s for 86 layers of Toffolis: a carry tree is 10.9 s, its 18 pairs of
levels and 6 single levels 0.08 to 0.83 s apart (0.67 s the first layer of the addition, of 2,085 Toffolis,
which waits for two batches of states).
- **The factories.** The machine has 1,160. The staged compiler places a call with its peak demand over its
  whole span, so two layers overlap only when their states together fit: a layer of 521 Toffolis beside one of
  260, not one of 1,042 beside one of 521, the first pair of a carry tree.
- **The legs.** The three legs of a layer run one after the other (3 × 35 ms), though they are on three
  registers: the three blocks of a `|CCZ>` state are consecutive, so the ports of the three windows alternate,
  and the scheduler reads the blocks of a loop as a range. The VM takes a loop's blocks into the frame around
  it as a range too, and its notes list bands that alternate among what it refuses without need
  ([its note on loops](../../../../../docs/design/VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md)); a schedule with the three legs together was not tried
  on it. A magic state is one band of blocks, so the lanes of a fix-up's ancillas do not apply.
- **The fix-ups.** A fix-up waits for the outcome that selects it, and the next layer's legs wait for this
  layer's frame updates: after the three legs a layer has two more windows of fix-ups, the readouts of the
  shared blocks and the frame updates (80 ms on the layer of 36 Toffolis, where the two-ancilla form had 69 ms
  of measurements between each fix-up's two ancillas).
- **A level of one Toffoli** (the last of a sweep) is no loop and gets no window: 0.42 s.
- **The depth.** The adder has 86 Toffoli layers where Draper's pairing of the carry tree's phases gives about
  44. The pairs are written ([above](#the-table-write-through-the-extractor-the-base-address-and-what-a-span-reads-13-november-second-batch)).
  Until 14 November none ran together here: the regions of two levels meet inside a block, both levels of a
  pair have windows on it, and two windows of two gadgets on one block at once would be one window with the
  products of both. (The note of the first batch gave another cause, that the two levels read the same wires
  as controls; they do not: level u - 1 of the carries reads level u - 2 of the propagates, level u of the
  propagates level u - 1.) That joint window is built
  ([above](#a-fix-up-under-its-outcome-its-ancilla-in-a-shared-block-and-two-levels-side-by-side-14-november)):
  a pair is one gadget and spans what its longer level does, which took a carry tree from 11.37 s to 9.31 s
  with the two-ancilla fix-ups. The pairs whose states together exceed the factories (the first of each
  sweep) still run one level after the other.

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
installed (27 MB and 492 MB); the receipts name them by md5 and the three steps make them again.

The figures are of 14 November, with
[the fix-up under its outcome, its ancilla in a shared block and the paired levels](#a-fix-up-under-its-outcome-its-ancilla-in-a-shared-block-and-two-levels-side-by-side-14-november).
Five earlier listings are replaced: that of 10 November (md5 `4264690e662ee81a6d2f2a1507a52602`, 218.9 years;
the `OLD=1` of the `lookup` step has its lowering options), that of 11 November (md5
`440a33dd09aee5662fc09da1c897c295`, 1,947.5 days; `OLD=2`), that of 12 November (md5
`2da98330b9d24ed5a658f478d0bb3958`, 1,248.9 days; `OLD=3`), that of the first batch of 13 November, with the
cat (md5 `0722c337730e9710b285bcac5dcd43b9`, 785.0 days; `OLD=4`) and that of its second batch, with the
extractor (md5 `332b00acbbf8755e79d25a98f8a5f689`, 642.2 days; `OLD=6`). The receipts of the last are kept in
[`Program/Nov13/`](Program/Nov13): the VM's walk of its exponentiation was running when it was replaced and
gave no verdict ([the verdict](#the-vms-verdict)).

| Step of the chain | Result on the whole program, unthickened windows |
|---|---|
| `.prog` to `.qppm` | the installed logical stage (the baseline's) |
| `.qppm` to `.qec` with windows | **35,088 windows of 968 shapes** carrying 423,752 products, written as 18,495 statements (a run of blocks is one loop; 13,080 are the readouts of shared blocks, a window each) in 102 of the stage's 207 gadgets (180 of them copies specialized to their arguments). 27,494,333 bytes, md5 `157ee5b7497d2cdfd0c459294de050ed`. The gadgets with windows are fewer than on 13 November (128) because the two levels of a pair are one gadget |
| Surgery certificate | **the stage's statements admitted, 968 of 968 window systems admitted** |
| The windowed stage against the serial one | **102 of 102 gadgets with windows do their serial stage's operations**, 9,387,231 of them on 984,036 logical qubits, outcomes and source cells; 8.4 million are the frames of the two copies of the table write (serial stage: the same lowering less the window pass and the options that act in it, md5 `aaadb5593ef707b5bb709c6b634d8ce3`) |
| `.qec` to `.sysprog` (staged compiler) | 2 hours 53 minutes (the scheduler 8,708 s, the simulation of the round units 1,469 s), a heap of 10.5 GB: **a listing of 1,467 units**, 492,488,047 bytes, 6,728,226 lines, md5 `c57cf3fe6467c9c30c14b1ce27770786`. 864 helper checks and 1,124 merges match `LP36`; **2,479,105 emitted rows of 1,238 round units measure their signed merged rows**, a unit with rows under records at every row measured, none and four draws (C2); **the two copies of the table write that run are measured through the extractor: 11,700 emitted rows of its 3 round units measure their rows at every valuation of the guards they read, and the emitted statements of each write, run at four patterns of the table on their first three blocks, give the product, keep every other logical and every check** (C2 extractors); 146,071 scheduled segments within every machine service (C6 capacity); P4, P5 and P6 keep the operations of every unit (4,401 comparisons). The compiler's checks of the finished listing (K6 on the listing, C6 spans and trips, L1, L2) and its allocation check (C5) are **not run**: see below |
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
   [above](#the-table-lookup). The compile with them peaked at 14 GB where it peaked at 9.4 GB.
7. **Layers that are packed calls** (13 November). With `frame-widths` and `call-windows` the scheduler's part of
   the compile is 51 minutes, and at the collector's setting used until then (a space overhead of 80) the
   compile was stopped at 17 GB while it wrote the listing. At an overhead of 40 (`OCAMLRUNPARAM=s=8M,o=40`,
   the default of `full-compile` now) its heap stays at 9 GB and the scheduler is no slower.
8. **The exponentiation's loops at a small size** (13 November, second batch). A small exponentiation with the
   program's loops was refused by the VM for the table's bits in its steps; with `bit-slots` it is validated
   ([above](#the-table-write-through-the-extractor-the-base-address-and-what-a-span-reads-13-november-second-batch),
   [the verdict](#the-vms-verdict)). The whole program's listing never had a table read in a step.
9. **A general copy with windows** (14 November). The comparison with the serial stage refused the small
   exponentiation: the general form of a pair of levels, kept beside its literal copies, had windows and an
   operand that names a formal. The pass leaves such a unit without windows
   ([the verdict](#the-vms-verdict)); in the whole program that is two gadgets, which no call of the paper
   point reaches with a trip.
10. **The time of the compile** (14 November). Three hours where it took 55 minutes: the stage has four times
   the statements and the round units are 1,238 where they were 508, a shape for each pattern of ports of a
   window on shared blocks. Written as loops over stretches of blocks that repeat, the readouts are a quarter
   fewer statements on a layer of 120 Toffolis and run together as well, but that layer was 445.8 ms for
   435.3 ms, and they stay a window each.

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
(`STAGE=reference`; listing md5 `df1aa7c5044dfb6523f3dffb8f08758c`, 22,906,660 bytes).

| | Serial | With windows | Ratio |
|---|---:|---:|---:|
| A layer of 2,085 Toffolis (`qclaInitG`) | 660.57 s | 0.670 s | 986 |
| A layer of 2,086 CNOTs (`qclaInitP`) | 159.73 s | 0.100 s | 1,597 |
| The carry tree (`qclaCarry`: two sweeps of paired levels) | 2,865.0 s | 10.88 s | 263 |
| **An addition of 2,086 bits** (`qclaInPlace`) | 7,689.7 s (2.1 h) | **23.37 s** | **329** |
| The table lookup before it (`decodedQROMSegCoh`, 1,024 entries of 2,048 bits) | 4,708.5 s | 32.51 s | 145 |
| The unlookup after it (`cxUnlookup`) | 363.9 s | 9.68 s | 38 |
| One lookup, addition and unlookup (`cxLaRunwayAt`) | 12,762.1 s (3.5 h) | 65.55 s | 195 |
| A pass of a multiplication (418 of those, with the copies of the exponent's window) | 5,335,238 s | 28,068 s | 190 |
| **The whole program** | **6,482,821,925,553,320,000 ns (205.4 years)** | **50,528,818,244,291,000 ns (584.8 days, 1.60 years)** | **128** |

The windowed column's parts of a step are those of [the step as a cut](#one-step-at-the-paper-point), the
same units (65.546 s and 65.537 s for the two registers a multiplication alternates). Both columns are of 14
November. The serial stage has the same lowering less the windows, so it has the paper's fix-up too, one
ancilla under the outcome that selects it, where the listings before had the two-ancilla form measured
whatever the outcome: one measurement after another that is 660.6 s a layer of 2,085 Toffolis for
1,092.7 s, and 205.4 years for the program where it was 275.5. That is why the ratios fall while the windowed
program gets shorter.

| The windowed program | 10 November | 11 November | 12 November | 13 November, the cat | 13 November, the extractor | 14 November |
|---|---:|---:|---:|---:|---:|---:|
| One step (s) | 13,591 | 286.2 | 167.1 | 98.3 | 73.9 | 65.5 |
| The program | 218.9 years | 1,947.5 days | 1,248.9 days | 785.0 days | 642.2 days | 584.8 days |
| Against its serial reference | 2.18 | 56 | 87 | 133 | 157 | 128 |
| The step's peak qubits (million) | | 19.4 | 21.4 | 31.4 | 23.0 | 9.3 |

On 10 November the lookup was 97.9% of a windowed step and was scheduled the same way in both columns. On 11
November the lookup's product went through a cat and its copy tree and phase grid into windows; on 12 November
the table write was cut and a fix-up's ancillas put in lanes; on 13 November a layer's fix-ups stopped waiting
for one another, the layers became packed calls, and the release was cut; then the product went through the
extractor, the frame updates lost their base address and a layer's blocks were requested and released at
their uses. On 14 November a fix-up became the paper's, under its outcome with one ancilla in a block that
trips share, the unlookup's shared wires and stored outcomes went into windows, and the two levels of a pair
of the carry tree were written side by side.

**What the program's 584.8 days are.** 393.7 days the exponentiation (506,616 steps of 67.1 s with the copies
of the exponent's window), 125.2 days the two coset preparations, 65.9 days the inverse Fourier transform and
the rest. The coset preparations are 2,086 controlled additions of a constant each, 43 minutes an addition: a
ripple-carry adder (`relocAdder`), which has no layer of Toffolis to put in a window, between two fan-outs of
the control over the register (`cPrepMasked`, 9.3 s each). They are the same with and without windows (62.62
days each in the windowed listing, 62.63 in the serial one; 66.66 with the two-ancilla fix-up), and with the
transform they are a third of the program.

The three legs of a Toffoli layer run one after another, not together: the three blocks of a `|CCZ>` state
are consecutive, so the ports of the three window groups interleave and the scheduler, which compares
footprints as ranges, orders them. A layer is three windows' time for its legs, which is in the 0.670 s; so
are two waits for its states, since 2,085 Toffolis need two batches of the 1,160 factories
([what is left in the addition](#one-step-at-the-paper-point)).

### The qubits

The serial listing peaks at 1,474,021 qubits, 1,447,200 of them the 1,608 resident blocks with their measure
qubits (468 and 432 a block). With windows the coset preparations hold 2.1 million, the Hadamards on the
exponent wires 1.7 million, the exponent measurement 1.9 million, and one lookup with its addition 9,365,597
(9,341,737 as a cut, without the copies of the exponent's window): 6.4 times the serial peak, for an addition
329 times shorter. On 13 November those were 9.9, 7.6, 13.6 and 23.1 million. The step reserves all 1,160
factories and 6,887,402 bits/µs of classical data, seven times the bandwidth the baseline machine states
(15,132,638 on 13 November). The extractors of the table's product, 360 edge qubits and 468 check qubits on
each of the word's 59 blocks, do not raise the peak, which is the addition's: its largest layer has 2,085
Toffolis.

| What the peak is made of | Qubits | |
|---|---:|---|
| The resident blocks | 1,447,200 | 1,608 blocks for the program's 57,865 wires: the code's rate, 36 logical qubits in 468 |
| The blocks of the `|CCZ>` states of a loop of 1,160 Toffolis | 3,132,000 | three blocks a Toffoli, 900 qubits each with their measure qubits (`factory_ccz`, 1,404 output qubits). One logical qubit of a block's 36 is used |
| The rest | about 4.8 million | the blocks the fix-ups' ancillas share, the windows' ancilla systems and their extraction qubits, the measurements off the data, and what is live beside that loop: the layer's second loop and the layers in flight. On the layer of 36 Toffolis, which runs alone, it is 1,986 qubits a Toffoli (3,894 on 13 November, the six blocks of a Toffoli's fix-ups not counted) |

Until 14 November a Toffoli held nine blocks: the three of its state and two for each of its three fix-ups,
one logical qubit of 36 used in each. A fix-up is now the paper's, one ancilla, and that ancilla is a label of
a block that the trips of an interval share
([above](#a-fix-up-under-its-outcome-its-ancilla-in-a-shared-block-and-two-levels-side-by-side-14-november)):
the 6,255 fix-ups of a layer of 2,085 Toffolis have their ancillas in 352 blocks where they had 12,510. It
needed the window whose products are each taken or not by a measured bit, which neither paper constructs. The
same option acts on every fresh block that a trip of a loop used alone as the port of a window: the three
`|Y+>` states of a Hadamard (9,087 blocks for the 3,029 exponent wires, now 255) and the two ancillas of an
exponent wire's measurement (6,058 blocks, now 169), which is where the peaks of those statements went.

The second row is what is left of how this lowering places an ancilla, and it is not what the code asks: a
magic state is delivered on three blocks, a logical qubit of each. With 36 states to three blocks the row
would be 36 times smaller; that is a state delivered into labels, a state injection, which is not in the
paper's construction or built here. The Cain–Xu paper's estimate for the whole machine is about 102,000
atoms.

With the first batch of 13 November the three fix-ups of a Toffoli held their blocks together (six of the
nine), and the VM counts the peaks of the layers in flight together: that was the step from 21.4 to 31.4
million. Since the second batch a layer is loops of at most 1,160 Toffolis, as many as the factories make at
once, and a block is held from its first use to its last: 23.0 million, and 9.3 million with the shared
blocks.

### The VM's verdict

The resource VM of this tree (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`), run as for the serial
listing: `--json --validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, one top-level statement at a time. Every report names the listing by
md5 (`c57cf3fe6467c9c30c14b1ce27770786`).

| Piece | What | Verdict | Runtime bound at its end (ns) | Peak qubits | Classical data (bits/µs) | VM cpu (s) |
|---|---|---|---:|---:|---:|---:|
| 1 | first coset preparation | `RESOURCE_VALIDATED` | 5,410,575,513,102,000 | 2,093,028 | 1,184,215 | 158 |
| 2 | second coset preparation | `RESOURCE_VALIDATED` | 10,821,150,897,555,000 | 2,097,445 | 1,186,353 | 153 |
| 3 | Hadamards on the 3,029 exponent wires | `RESOURCE_VALIDATED` | 10,821,151,040,928,000 | 1,726,308 | 941,107 | 27 |
| 4 | `X(ctrlWire)` | `RESOURCE_VALIDATED` | 10,821,151,040,929,000 | 1,447,200 | 694,656 | 6 |
| 5 | the modular exponentiation: a loop over 303 pairs of multiplications, then a tail of no trip at 606 | **no verdict**: the whole statement was not walked on this listing; on the listing of 13 November its walk was stopped at 16 GB of memory after 56.9 cpu-hours, without a verdict ([below](#the-vms-verdict)) | | | |
| | its tail (`--inner 2`) | `RESOURCE_VALIDATED` | 44,837,696,939,473,000 at the tail's end | 1,447,200 | 694,656 | 41 |
| | one lookup with its addition and unlookup and the copies of the exponent's window, as a program of its own (`--root`) | `RESOURCE_VALIDATED` | 67,149,153,000 (its own span) | 9,365,597 | 6,887,402 | 1,333 |
| 6 | the inverse Fourier transform | `RESOURCE_VALIDATED` | 50,528,723,400,044,000 | 1,451,237 | 697,249 | 6,231 |
| 7 | the exponent measurement | `RESOURCE_VALIDATED` | 50,528,723,511,908,000 | 1,896,786 | 1,087,122 | 26 |
| 8 | the final measurement loop | `RESOURCE_VALIDATED` | 50,528,818,244,291,000 | 1,448,066 | 695,526 | 11 |

Receipts: [`Program/Pieces/`](Program/Pieces), one VM report per row, and the root call of the seventh row
in `5.lookup-addition.root.windowed.txt`. The lookup with its addition is also validated as a cut of its own,
without the copies of the window: [65,537,135,000 ns](#one-step-at-the-paper-point). The same rows for the
listing of 13 November are in [`Program/Nov13/Pieces/`](Program/Nov13/Pieces): there the coset preparations
held 9.9 million qubits, the Hadamards 7.6 million and the exponent measurement 13.6 million
([the qubits](#the-qubits)).

**The exponentiation's loops at a small size.** `reproduce.sh OUT modexp` compiles an exponentiation of four
multiplications by a multiplier of 18 windows with the same options: the loops the whole program has around
its lookups, 144 lookups of 16 words of 16 bits with their additions and unlookups, the multiplications a loop
of `numMults/2` trips. Without `bit-slots` the VM refuses it two seconds into its walk (`NONUNIFORM_LOOP:
universally bounded table T cannot provide an exact execution value`: the loop over a pass's steps has the
table bits of a lookup in its step). With it: `RESOURCE_VALIDATED`, 2,562,464,088,000 ns on 878,562 qubits in
87 s of cpu with the recipe of 13 November. The VM walks the lookup with its addition once for each of its two
copies, with the table offset, the record bases and the loop index as parameters of the walk, and takes the
other 142 calls from those two walks (receipts `Lookup/modexp18.windowed.nov13.*`; the `.vm.diag` file has the
VM's count of its walks). So the two nested loops and the alternation of the two registers are walked by the
VM as the program has them. What this small program does not have is a window of the multiplier that moves
across blocks: its multiplier is in one block.

With the recipe of 14 November it is `RESOURCE_VALIDATED` at 1,613,412,720,000 ns on 395,719 qubits in 316 s of
cpu: 441 windows of 166 shapes, 40 of 40 gadgets with windows doing their serial stage's operations (receipts
`Lookup/modexp18.windowed.*`). The VM's diagnostics list the 400 most walked units, and the lookup with its
addition is no longer among them; their cpu table has its two copies as walks with parameters, 254 s and 49 s.
This program is where the comparison first refused the new recipe: the general form of the carry tree, kept
beside the two literal copies with the register's base a formal, had a pair gadget whose first loop is on
literal wires and whose second is not, and a unit with windows and an operand that is no literal cannot be
compared. The pass now leaves such a unit without windows
([the pass](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-pass)).

**The exponentiation at the paper point.** The walk of statement 5 was started on the listing of 13 November
(`PIECES=5`) and gave no verdict. It was stopped after 204,846 s of cpu (56.9 hours, from 13 to 16 November)
when the VM's memory reached 16 GB, the limit set for that run on a computer of 24 GB; the VM had written no
report. It was not started on the listing of 14 November, whose exponentiation has the same loops. Its
diagnostics (`FORMALRV_VM_DIAG`) say what it did. It walks the lookup with its addition once, with the
offsets as parameters (503 s). The loop over the 418 steps of a pass it cannot take as one: a step reads a
window of the multiplier, 5 wires at `5k` of a register, whose block and position in it are `(5k + i)/36` and
`(5k + i) % 36`, not affine in the step k. In the first 3 hours it cut the loop at that operand 706 times,
was refused the parametric walk of a step 35 times (`OPERAND: negative physical index`), walked the step for
35 pieces of the loop, and compared the records of the pieces for an hour and a half (208 million
comparisons). It never left the first of the 303 pairs of multiplications. At the stop it had cut the loop at
that operand 4,514 times and been refused the parametric walk of a step 455 times, had walked the pair's two
multiplications 10 and 7 times with parameters, and was comparing records in the second pass of the first;
its count of the listing's statements had stood at 3,375,887 of 3,863,750 since the eighth hour. The four
multiply-add passes of the pair account for 204,536 s of the cpu and the walks of the step inside them for
1,541 s: the time went to the passes' own frames, and 346 of the VM's 377 progress lines are in its comparison
of records. The small exponentiation has no such operand: its multiplier is in one block. The diagnostics at
the stop and the progress lines at which the statement count changed, with the last and the VM's closing
lines, are with the receipts of that listing
([`5.vm.diag`](Program/Nov13/Pieces/5.vm.diag), [`5.vm.progress.txt`](Program/Nov13/Pieces/5.vm.progress.txt)).

**What this establishes.** The VM has validated seven of the eight statements of the windowed listing against
every contract and the machine's capacities: allocation and release, exclusive use of every qubit by the
windows that run at once, the reservations. The program's end, 50,528,818,244,291,000 ns (584.8 days, 1.60
years), is the compiler's schedule for the exponentiation with VM verdicts before and after it; the serial
listing's end, 6,482,821,925,553,320,000 ns, stands the same way (VM verdicts on its statements 1 to 4 and 6
to 8 and on its exponentiation's tail; receipts in [`Program/Reference/`](Program/Reference)).

**What it does not.** The exponentiation is 67.3% of the schedule (393.7 of the 584.8 days), and the VM has
not walked it on this listing. It has walked the unit the statement repeats: the 418 steps of a multiply-add
pass are that unit at shifted frames, a multiplication is two passes, and the loop runs 303 pairs. It has
walked those two loops and the alternation of the registers on the small exponentiation. What holds the units
together in the whole program's listing has the compiler's checks (C6 capacity on every scheduled segment, K4
to K6) and not the VM's.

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
| The exponentiation of four multiplications (13 November, second batch) | 41 | 11,050 | the same |
| One step at the paper point (13 November, second batch) | 60 | 4,883,944 | the same |
| The whole program (13 November, second batch) | 128 | 9,930,729 | the same |
| The exponentiation of four multiplications (14 November) | 40 | 7,322 | the same |
| One step at the paper point (14 November) | 51 | 4,633,336 | the same |
| The whole program (14 November) | 102 | 9,387,231 | the same |
| The whole program as first lowered (2026-11-10, before the fix) | 117 | | **52 differ**: 26 copies of `qclaPLevel` and 26 of `qclaCLevel`, each with a frame that reads record bands nothing writes |

## Scope

The certificate's checks are on the ideal circuit: every window measures exactly its listed products, keeps the
rest of the logical space and has complete frame corrections; the comparison with the serial stage says that
those products are the serial merges', each once, read by the same statements; C2 simulates every emitted row;
the VM validates the schedule against the machine's contracts. The obligations of the thickened windows are the hypotheses of
the paper's theorem for a phenomenological fault distance at an assumed code distance of 20; the theorem is
cited. Fault tolerance is not this study's question, and nothing here bounds circuit-level faults, names a
decoder or accounts for atom loss.
