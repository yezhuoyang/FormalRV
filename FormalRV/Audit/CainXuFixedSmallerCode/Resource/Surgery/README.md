# CainXuFixedSmallerCode: surgery windows, the Toffoli layer and the adder

[Resource findings](../README.md) · [Guide](../../README.md) · [The construction](../../../../../docs/design/CANONICAL_LP_SURGERY.md)

A window is one merged code: the data blocks, an ancilla system built from the columns and rows of the measured
logical operators, and `d = 20` rounds of its checks. The windows of the first three sections are thickened to
`m = 4` layers with `t = 5` parallel copies of each weight-2 edge, the paper's values for this code
(`m = gamma_A`, `m t = d`). Thickening serves a window's fault distance only: what it measures, the checks of
the chain on it and the VM's verdict do not depend on it. Fault tolerance is outside this study's question
(owner, 2026-11-10: the correctness of the parallel surgery and its fit in the chain), so the
[fourth section](#the-same-cuts-with-unthickened-windows) runs the same cuts with windows of one layer and one
copy, and the [whole program](#the-whole-program-with-windows) is lowered that way.

Each row below was produced by [`../Tools/reproduce.sh`](../Tools/reproduce.sh) and is stored as the tool's
report (`*.report.json` or `*.obligations.json`: the admission result, the sizes and the seven obligations) and
the VM's report of the compiled window (`*.vm.json`). The VM runs as for the baseline:
`FORMALRV_VM_ACTUAL_SERVICES=1 --json --validate-resources --provenance`, on
[`../Inputs/CainXuFixedSmallerCode.machine`](../Inputs/README.md).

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
| `.qec` stage (md5) | `d4822873bfff166e180ce596f023927b` | `c207fa9bb90634a3592f4fa5a747ab77` |
| Windows | none | 9 windows of 5 shapes, 12 products each; each a data block and 12 port blocks |
| A window's ancilla | | 6,864 qubits, 312 of them bridge qubits; 12,636 rows a round (5,616 code checks, 3,840 vertex checks, 3,180 flux checks) |
| Certificate and obligations | | 5 of 5 systems admitted; 35 of 35 obligations hold |
| Staged compiler, check C2 | | 9,775 emitted rows of 10 round units measure their merged rows |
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
| `.qec` stage (md5) | `72488a825f3a97b48b37ae43e6083208` | `cc45da4d9dec6c4c5a0cfd106eae4cf8` |
| Windows | none | 42 windows of 26 shapes: 18 of 3 products, 11 of 7, 9 of 2, 2 of 8, 2 of 6 (177 products) |
| Certificate and obligations | | 26 of 26 systems admitted; 182 of 182 obligations hold |
| Staged compiler, check C2 | | 50,050 emitted rows of 52 round units measure their merged rows |
| **VM runtime bound** | **36,602,321,000 ns** | **16,790,525,000 ns** |
| **VM peak qubits** | 5,188 | **96,836** |
| VM: factories in use at once; decoders | 1; 19 | 7; 85 |
| Staged compile; VM | 11 s; 2 s | 329 s, 3.2 GB; 318 s |

The same cut on the baseline's LP24, serial: 215,479,454,000 ns on 45,152 qubits.

The adder gains a factor 2.2 where the layer gains 7.5. Its Toffoli layers are windows; its CNOT layers (the
propagate bits, the sum) and its Clifford fix-ups between windows are still lowered one measurement after
another, and a window of two or three products costs the same 20 rounds as one of twelve.

## The same cuts with unthickened windows

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT layer` and `.. adder`; receipts `Layer/initG12.unthickened.*` and
`Adder/add8.unthickened.*` (the certificate's report of the stage's statements and systems, and the VM's report).

| | The Toffoli layer | The 8-bit adder |
|---|---:|---:|
| `.qec` stage (md5) | `5e059931a62b5ce7668b7b3c65510363` | `18e37a878a8c06b4da5b53d9483a8f43` |
| Windows | 9 of 5 shapes | 42 of 26 shapes |
| A window's ancilla | 1,476 qubits (12 of them bridge qubits) for a window of 12 products, against 6,864 thickened | |
| Certificate | statements admitted; 5 of 5 systems admitted | statements admitted; 26 of 26 systems admitted |
| Staged compiler, check C2 | 5,105 emitted rows of 10 round units measure their merged rows | 26,351 rows of 52 round units |
| **VM runtime bound** | **1,021,911,000 ns** | **16,773,325,000 ns** |
| **VM peak qubits** | **126,348** | **74,798** |
| Staged compile; VM | 12 s; 3 s | 126 s, 2.7 GB; 36 s |

The runtime is the thickened one within 1% (the round count is the same and a round's length is set by the
code's checks); the qubits fall by a fifth, since most of a window's footprint is its port blocks. The serial
figures are the ones above: 7,562,196,000 ns and 36,602,321,000 ns on 5,188 qubits.

## The whole program with windows

`LP_LAYERS=1 LP_COPIES=1 reproduce.sh OUT full-windows`, then `.. full-compile`. Receipt:
[`Program/windowed.unthickened.certificate.json`](Program/windowed.unthickened.certificate.json).

| Step of the chain | Result on the whole program, unthickened windows |
|---|---|
| `.prog` to `.qppm` | the installed logical stage (the baseline's) |
| `.qppm` to `.qec` with windows | 12 s: **20,168 windows of 312 shapes** carrying 273,284 products (3,932 windows of 36 products, 4,563 of 18, 4,068 of one), in 362 gadgets (289 of them copies specialized to their arguments); 31,463,108 bytes, md5 `21208db4b80def7da3984086a4819075` |
| Surgery certificate | 5 s: **the stage's statements admitted, 312 of 312 window systems admitted** |
| `.qec` to `.sysprog` (staged compiler) | **no listing.** Two refusals on the way, then memory: see below |
| VM | not reached |

What the staged compiler met, in order:

1. `cPrepMasked__addBase_v49717_n_v2086: the members' blocks are not proved inside over LogicData[..]`. A family
   merge over 2,086 wires, in a copy of its gadget with the family's size pinned: the range's width had folded to
   the literal 59, a shape the range check did not prove. The rule is added with its exact bound
   (`Sysc_expand.range_covers`, test `family_range`): 59 blocks of 36 hold 2,089 wires wherever they start.
2. `natural index multiplication overflow`: the same pinning turns a family's mask into `2^(2086 - (j + 1))` at a
   literal member. The option `seam-layer` keeps a power wider than a machine integer symbolic; the step passes
   it.
3. Memory. Expansion (P2) takes 189 s and leaves a 5.6 GB heap; the simulation of the emitted rows (C2) passes
   12 GB before the scheduler starts, and the run is stopped (a 24 GB machine shared with other work).

The cause of the third is the form of the windowed stage, not the windows. The pass writes one window statement
per data block and cuts every loop that reads a window's outcomes at the block's ends; a layer of the 2,086-bit
adder is 58 blocks, so a gadget of the adder holds about a thousand window statements, where the serial stage
holds one loop. The staged compiler's cost follows that count: for the 8-bit adder's 42 windows, 126 s and
2.7 GB, 112 s of it in the scheduler. A run of full blocks of one shape written as one loop over the blocks
would bring the count back to a few statements a layer;
[the design note](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-whole-program) states what that needs.
It is the first open obligation of this study's parallel result. With the paper's thickening the same lowering
gives the same 20,168 windows in a 58,563,836-byte stage (md5 `5fa4bbbf8eddb35ced2bf9e1a1c8efea`).

## Scope

The certificate's checks are on the ideal circuit: every window measures exactly its listed products, keeps the
rest of the logical space and has complete frame corrections; C2 simulates every emitted row; the VM validates
the schedule against the machine's contracts. The obligations of the thickened windows are the hypotheses of
the paper's theorem for a phenomenological fault distance at an assumed code distance of 20; the theorem is
cited. Fault tolerance is not this study's question, and nothing here bounds circuit-level faults, names a
decoder or accounts for atom loss.
