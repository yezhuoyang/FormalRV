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

## The whole program with windows

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT full-windows`, then `.. full-compile` and `.. full-vm`. Receipts in
[`Program/`](Program): the certificate's report, the comparison with the serial stage, the compiler's report
and one VM report per piece. The stage and the listing are not installed (11 MB and 190 MB); the receipts name
them by md5 and the three steps make them again.

| Step of the chain | Result on the whole program, unthickened windows |
|---|---|
| `.prog` to `.qppm` | the installed logical stage (the baseline's) |
| `.qppm` to `.qec` with windows | 10 s: **24,020 windows of 316 shapes** carrying 348,326 products (4,274 windows of 36 products, 8,007 of 18, 4,074 of one). 21,335 of them are 1,234 statements in loops over runs of blocks, 2,685 stand alone: 3,919 window statements in 121 of the stage's 249 gadgets (231 of them copies specialized to their arguments). 10,918,954 bytes, md5 `710a7475071b19ab05a0013b804333aa` |
| Surgery certificate | 2 s: **the stage's statements admitted, 316 of 316 window systems admitted** |
| The windowed stage against the serial one | 15 s: **121 of 121 gadgets with windows do their serial stage's operations**, 1,704,381 of them on 1,577,927 logical qubits, outcomes and source cells (serial stage: the same options less the window pass, md5 `aa8ff713123426e15695c7121a2c15ef`) |
| `.qec` to `.sysprog` (staged compiler) | 2,969 s, 8.9 GB: **a listing of 584 units**, 190,409,317 bytes, 2,235,625 lines, md5 `4264690e662ee81a6d2f2a1507a52602`. 864 helper checks and 3,663 merges match `LP36`; **164,001 emitted rows of 318 round units measure their signed merged rows** (C2); 85,623 scheduled segments within every machine service (C6 capacity); P4, P5 and P6 keep the operations of every unit (1,752 comparisons). The compiler's checks of the finished listing (K6 on the listing, C6 spans and trips, L1, L2) and its allocation check (C5) are **not run**: see below |
| VM | **7 of the program's 8 statements are `RESOURCE_VALIDATED`**, with no gadget contract inferred: the two coset preparations, the Hadamards, `X(ctrlWire)`, the inverse Fourier transform, the exponent measurement and the final measurements. Of the eighth, the exponentiation, the VM validates the unit it repeats 506,616 times (one table lookup with its addition and unlookup) and its empty tail loop; **its walk of the whole statement did not end** and was stopped after 113 cpu-minutes ([the verdict](#the-vms-verdict)) |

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

### What the windows change

Times are the listings' own (a gadget's declared span, a call's start); the serial column is the same source
lowered with the same options less the window pass and compiled on the same machine (md5
`35c6620335998a2e14801239ee5c864c`).

| | Serial | With windows | Ratio |
|---|---:|---:|---:|
| A layer of 2,085 Toffolis (`qclaInitG`) | 1,311.99 s | 1.624 s | 808 |
| A layer of 2,086 CNOTs (`qclaInitP`) | 197.12 s | 0.135 s | 1,456 |
| The carry tree (`qclaCarry`: four phases of 11 levels) | 5,672.9 s | 39.4 s | 144 |
| **An addition of 2,086 bits** (`qclaInPlace`) | 14,757.9 s (4.1 h) | **82.5 s** | **179** |
| The table lookup before it (`decodedQROMSegCoh`, 1,024 entries of 2,048 bits) | 14,393.7 s | 13,299.3 s | 1.08 |
| One lookup, addition and unlookup (`cxLaRunwayAt`) | 29,715 s (8.3 h) | 13,589 s (3.8 h) | 2.19 |
| A pair of multiplications (4 × 418 of those, with the copies of the exponent's window) | 49,687,113 s | 22,724,567 s | 2.19 |
| **The whole program** | **15,077,489,123,680,365,000 ns (477.8 years)** | **6,907,835,569,335,751,200 ns (218.9 years)** | **2.18** |

The parallel surgery does what the paper says of it where it applies: a layer of 2,085 Toffolis is 1.6 s, not
22 minutes, and the addition 82 s, not four hours. The program gains a factor 2.2 because 97.5% of its windowed
time is the table lookup, and the lookup is not Toffoli layers. Of its 13,299 s, 13,283 are the writing of the
table and the two copies of the address bits, which the serial listing schedules the same way:

- **The writing of the table** (`decQROMWrite`, 9,362 s). For each of the 1,024 addresses the stage has three
  measurements: `Z Z` of the address's line with a fresh ancilla block, one product of X on that ancilla and on
  every set bit of the 2,048-bit word, and Z of the ancilla. The second is one product of up to 2,049 logical
  qubits over 59 blocks. The staged compiler measures it through one helper qubit a round, coupled to the
  word's bits one after another (a `fanLadderX` call a bit, 221 µs): a round is 452.6 ms where a window's is
  1.2 to 2.1 ms, the 20 rounds 9.05 s, an address 9.14 s.
- **The copies of the ten address bits to their 1,023 lines and back** (`decQROMCopies`, 1,960 s each way):
  1,023 controlled-NOTs in a tree, each three measurements with a fresh ancilla block (94.5 ms), one at a
  time, 97 s of operations. The other 1,864 s are the schedule's: level `k` of the tree has (9 - k) 2^k gates,
  the loop over the levels has one pitch, and the scheduler takes the bound of 9 × 256 gates for it, 217.7 s a
  level.

The window pass takes neither. A window holds products of one data qubit with one port. The table's product is
one product of many data qubits (the pass's log: `a statement this pass does not know`), and the tree's
operands are at `2^j` (`not affine in j`), though the gates of one level act on different qubits. For a product
of high weight the paper has the extractor, an ancilla graph joined to every qubit of the product at once, for
one block; it is not built here, and neither is its joining over the 59 blocks of a word.

The two coset preparations (94 days each, the same with and without windows) are 2,086 controlled additions of
a constant, 64 minutes each: a ripple-carry adder (`relocAdder`, 1.83 s a bit, 3,819 s), which has no layer of
Toffolis to put in a window, between two fan-outs of the control over the register (`cPrepMasked`, 9.3 s each,
a product measured as the table's is).

The three legs of a Toffoli layer run one after another, not together: the three blocks of a `|CCZ>` state
are consecutive, so the ports of the three window groups interleave and the scheduler, which compares
footprints as ranges, orders them. A layer is three windows' time, which is in the 1.624 s.

### The qubits

The windowed schedule holds more than the serial one, as on the cuts: a layer of windows over a register keeps
every port block of the layer at once. The serial listing peaks at 1,474,151 qubits (1,447,200 of them the 1,608
resident blocks with their measure qubits). With windows the coset preparations hold 5.6 million, the Hadamards
on the exponent wires 11.1 million, and one lookup with its addition 19,382,106: 13 times the serial peak, for
an addition 179 times shorter. That unit reserves all 1,160 factories, 26,628 decoders and 9,745,646 bits/µs of
classical data, ten times the bandwidth the baseline machine states.

### The VM's verdict

The resource VM of this tree (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`), run as for the serial
listing: `--json --validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, one top-level statement at a time. Every report names the listing by
md5 (`4264690e662ee81a6d2f2a1507a52602`).

| Piece | What | Verdict | Runtime bound at its end (ns) | Peak qubits | Classical data (bits/µs) | VM cpu (s) |
|---|---|---|---:|---:|---:|---:|
| 1 | first coset preparation | `RESOURCE_VALIDATED` | 8,155,652,791,930,000 | 5,590,540 | 3,702,668 | 53 |
| 2 | second coset preparation | `RESOURCE_VALIDATED` | 16,311,305,584,517,000 | 5,590,612 | 3,702,668 | 53 |
| 3 | Hadamards on the 3,029 exponent wires | `RESOURCE_VALIDATED` | 16,311,305,802,366,084 | 11,061,688 | 6,371,002 | 10 |
| 4 | `X(ctrlWire)` | `RESOURCE_VALIDATED` | 16,311,305,802,367,084 | 1,447,200 | 694,656 | 2 |
| 5 | the modular exponentiation: a loop over 303 pairs of multiplications, then a tail of no trip at 606 | **no verdict** for the loop: the walk was stopped after 113 cpu-minutes. The tail (`--inner 2`): `RESOURCE_VALIDATED` | 6,901,855,058,456,951,200 at the tail's end | | | |
| | one lookup with its addition and unlookup, as a program of its own (`--root`) | `RESOURCE_VALIDATED` | 13,591,250,526,790 (its own span) | 19,382,106 | 9,745,646 | 345 |
| 6 | the inverse Fourier transform | `RESOURCE_VALIDATED` | 6,907,835,473,591,925,200 | 1,449,311 | 695,953 | 5,741 |
| 7 | the exponent measurement | `RESOURCE_VALIDATED` | 6,907,835,474,603,368,200 | 10,186,436 | 6,371,002 | 17 |
| 8 | the final measurement loop | `RESOURCE_VALIDATED` | 6,907,835,569,335,751,200 | 1,448,154 | 695,522 | 8 |

Receipts: [`Program/Pieces/`](Program/Pieces), one VM report per row.

**What this establishes.** The VM has validated seven of the eight statements of the windowed listing against
every contract and the machine's capacities: allocation and release, exclusive use of every qubit by the
windows that run at once, the reservations. The program's end, 6,907,835,569,335,751,200 ns (79,952 days, 218.9
years), is the compiler's schedule for the exponentiation with VM verdicts before and after it; the serial
listing stands the same way (its exponentiation was stopped after 102 cpu-minutes).

**What it does not.** The exponentiation is 99.7% of the schedule, and the VM has not walked it. It has walked
the unit the statement repeats: the 418 steps of a multiply-add pass are that unit at shifted frames, a
multiplication is two passes, and the loop runs 303 pairs. The VM takes 6 minutes for one unit; its walk of one
pass as a program of its own (418 units) was stopped after 74 cpu-minutes, and of the statement after 113. At
that rate the statement's 506,616 units are beyond this machine. What holds the units together in the listing
(`for k < 418 every 13,591,250,526,790 ns`, `for m < numMults/2 every 22,724,566,840,444,172 ns`) has the
compiler's checks (C6 capacity on every scheduled segment, K4 to K6) and not the VM's.

## The windowed stage against the serial stage

`window_trace SERIAL.qec WINDOWED.qec` ([what it compares](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage)).
The serial stage is the same source lowered with the same options less the window pass; a gadget with a window
must do the same measurements, preparations, frame updates and record reads on every logical qubit and outcome
as the gadget of that name there, in the same order wherever two of them share one. The script runs it on
every windowed stage and stops when a gadget differs.

| Stage | Gadgets with windows | Their logical operations | Verdict |
|---|---:|---:|---|
| The Toffoli layer (thickened and unthickened) | 1 | 576 | the same |
| The 8-bit adder (thickened and unthickened) | 8 | 1,134 | the same |
| The layer of 720 Toffolis | 1 | 34,560 | the same |
| The whole program | 121 | 1,704,381 | the same |
| The whole program as first lowered (2026-11-10, before the fix) | 117 | | **52 differ**: 26 copies of `qclaPLevel` and 26 of `qclaCLevel`, each with a frame that reads record bands nothing writes |

## Scope

The certificate's checks are on the ideal circuit: every window measures exactly its listed products, keeps the
rest of the logical space and has complete frame corrections; the comparison with the serial stage says that
those products are the serial merges', each once, read by the same statements; C2 simulates every emitted row;
the VM validates the schedule against the machine's contracts. The obligations of the thickened windows are the hypotheses of
the paper's theorem for a phenomenological fault distance at an assumed code distance of 20; the theorem is
cited. Fault tolerance is not this study's question, and nothing here bounds circuit-level faults, names a
decoder or accounts for atom loss.
