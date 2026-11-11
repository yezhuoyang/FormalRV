# CainXuFixedFixCode: surgery windows on LP24, the Toffoli layer and the adder

[Resource findings](../README.md) · [Guide](../../README.md) · [Inputs](../Inputs/README.md) · [The construction](../../../../../docs/design/CANONICAL_LP_SURGERY.md)

The windows are the same construction as for the [smaller code](../../../CainXuFixedSmallerCode/Resource/Surgery/README.md),
with one difference that follows from LP24's seed, its residual rows.

**Residual rows.** Every window on a column of a block also measures that column's two pivot-only `Z` operators,
and every window on a row its two `X` operators ([the residual sector](../Inputs/README.md#the-residual-sector)).
The window's system lists them as products of their own, with outcome bits nothing reads. They change nothing
of the program when no wire sits on a residual label, and the window pass checks that on the stage it rewrites:
every label the stage names on a block is below 1,456 (`Surgery_windows_pass.residual_idle`). The stage is
therefore lowered on the canonical labels, `prepare_qec --wires-per-block 1456`; on the default layout of 1,480
wires a block the pass refuses the window and names the label it found.

**Thickening.** Thickening serves a window's fault distance only, which is outside this study's question
(owner, 2026-11-10: the correctness of the parallel surgery and its fit in the chain). The
[layer](#the-toffoli-layer) and the [adder](#the-adder) run with unthickened windows, one layer and one copy.
The [single windows](#single-windows) below were built earlier at the thickening the paper's theorem asks of
this seed: LP24's pivot block is not invertible, the seed is monomial with three rows, and Theorem
formal-surgery-distance-preserving (iii) asks for `m` layers with `2 m >= d`, 12 layers at the assumed distance
24 (4 for the smaller code), with 2 parallel copies of a weight-2 edge between blocks.

Receipts are stored as for the smaller code: the tool's report (admission, sizes, and for a thickened window
its obligations), the comparison of a windowed stage with its serial stage (`*.trace.json`) and the VM's report
of the compiled listing, on the baseline's machine.

**Receipts replaced on 2026-11-10.** The adder's windowed stage installed before was a wrong program: in the P
and C levels of the carry tree the frames kept reading the record bands of merges that had moved into windows.
The certificate had admitted it; the comparison with the serial stage
([what it is](../../../../../docs/design/CANONICAL_LP_SURGERY.md#the-windowed-stage-against-the-serial-stage))
does not. The window pass is fixed, the stages below are regenerated, and each `*.trace.json` says that the
stage does its serial stage's operations, the residual rows left out. Two further changes of the pass are in
them: a window's port part is declared once for every window with that port, and the carry tree's levels on the
way down get windows too (51 windows in the adder where there were 42).

## Single windows

`reproduce.sh OUT windows`; receipts in [`Windows/`](Windows).

| Window | `column0` | `star1` |
|---|---|---|
| Products | `Z` of the 364 canonical labels whose operators lie on one column of a block (grid column 0: four rows of 91 positions) | `Z` of label 0 of a block times `Z` of label 0 of a second block |
| Also measured | the column's 2 residual `Z` rows | 2 residual `Z` rows on each block's column |
| Layers; copies | 12; none (no weight-2 edge) | 12; 2 |
| Vertex checks; ancilla qubits; flux checks | 7,644; 10,283; 3,003 | 6,576; 12,604 (46 of them bridge qubits); 6,040 |
| Rows a round | 14,469 | 20,260 |
| The merged code | `[[15561, 1114]]` = 1,480 - 366 logical qubits; checks of weight at most 11 | `[[23160, 2955]]` = 2,960 - 5 |
| Certificate | admitted | parts and system admitted |
| Obligations | 7 of 7 hold | 7 of 7 hold |
| Staged compile (check C2) | 3 minutes; 14,469 emitted rows of one round unit measure their merged rows | 62 s; 20,260 emitted rows of two round units |
| **VM** | **`RESOURCE_VALIDATED`: 13,905,000 ns, 62,790 qubits** (2,494 cpu-seconds) | no verdict: the walk was stopped at a footprint of 9.3 GB after 62 s |

`column0` is the most a single window on LP24 can do: a quarter of a block's canonical labels in 24 rounds of
0.58 ms, with an ancilla of 1.9 times the block. Its listing has md5 `90996bbf4d0ccf2f9481221c5bef3708`, which
the stored verdict names. The VM needs a great deal of memory for these windows: a second run on the same listing
was stopped at 17 GB, and the walk of `star1` was stopped at the 9 GB this shared machine could give it. The
[smaller code's](../../../CainXuFixedSmallerCode/Resource/Surgery/README.md) 37-block window takes the same VM 19
seconds. `reproduce.sh OUT windows` runs both walks to the end and needs that memory.

## The Toffoli layer

`reproduce.sh OUT layer`; receipts [`Layer/initG12.serial.vm.json`](Layer/initG12.serial.vm.json),
[`Layer/initG12.unthickened.certificate.json`](Layer/initG12.unthickened.certificate.json),
[`Layer/initG12.unthickened.trace.json`](Layer/initG12.unthickened.trace.json) and
[`Layer/initG12.unthickened.vm.json`](Layer/initG12.unthickened.vm.json). The same program as for the smaller
code and the baseline comparison: `qclaInitG(12, 0, 12, 1, 23)`, twelve Toffolis on 36 wires, which are the
canonical labels 0 to 35 of one LP24 block; each CCZ state arrives on label 0 of three further blocks.

| | Serial lowering | With windows (one layer, one copy) |
|---|---:|---:|
| `.qec` stage (md5) | `8bdeaac680a7cbd3b042461f6be559bb` | `2649c47cd778ef44e6003cc4aafd30b7` (3.5 MB) |
| Windows | none | 9 windows of 5 shapes, each a data block and 12 port blocks |
| Products of a window | | 12 of the program and 32 residual rows (8 on the data block's four columns, 2 on each port block); 30 residual rows for an `X` window (three rows of the data block) |
| A window's ancilla | | 4,380 qubits (an `X` window: 4,107), 12 of them bridge qubits |
| Residual labels idle | | checked on the stage: every label below 1,456 |
| Certificate | | the stage's surgery statements admitted (A-T1 to A-T6); 5 of 5 systems admitted |
| The windowed stage against the serial one | | 1 gadget with windows, the same operations; of the windows' 390 products, 282 residual rows are left out |
| Staged compiler, check C2 | | 32,276 emitted rows of 7 round units measure their merged rows |
| Staged compile; VM | 56 s, 1.9 GB | VM: 309 cpu-seconds; listing md5 `57e87459568e36880b8a4cc426a0777b` (88 MB). Before the ports shared one part: 141 s and 5.8 GB to compile, 4.2 GB in the VM; not measured again |
| **VM runtime bound** | **14,206,020,000 ns** | **1,310,247,000 ns** |
| **VM peak qubits** | 45,152 | **1,213,180** |
| VM: factories in use at once; decoders | 1 | 12; 145 |

So the parallel layer on LP24 passes every stage of the chain: 10.8 times shorter than the serial layer on the
same basis, and 32 times shorter than the baseline's (41,971,236,000 ns on 45,152 qubits, the same cut on the
baseline's declared basis, `reproduce.sh OUT baseline` of the
[smaller-code study](../../../CainXuFixedSmallerCode/Resource/Tools/reproduce.sh)). It holds 27 times the serial
layer's qubits: a port is a whole LP24 block, 9,100 data and measure qubits for one logical qubit of a CCZ or
`|Y+>` state, and the gadget allocates the ports of its nine windows together, 108 blocks. The same layer on
the smaller code takes 1.02 s on 126,348 qubits.

No check of the staged compiler refuses the layer, and its allocation check (C5) proves all 8,014 separations.
Its check of a loop's trips on the finished listing (C6 trips) does not prove every pair apart: of 3,408,854
pairs of operations of two overlapping trips it lists 1,476,878 whose ancilla ranges it cannot separate (the
serial layer: none), and their order is the VM's to judge, as on
[the smaller code](../../../CainXuFixedSmallerCode/Resource/Surgery/README.md#the-same-cuts-with-unthickened-windows).

**Thickened to 12 layers** (`LP_LAYERS=12 LP_COPIES=2 reproduce.sh OUT layer`; stage md5
`b2941dc4e8e765d09fc60ba21f18afa4`, 12.9 MB) the same nine windows hold 101,016 ancilla qubits each (150,846
rows a round; the merged code is `[[169630, 19196]]`). The certificate admits the stage and all 35
fault-distance obligations hold ([`Layer/initG12.thickened.obligations.json`](Layer/initG12.thickened.obligations.json);
15 minutes, 15 GB). Its staged compile was stopped unfinished after 47 minutes at 7.1 GB and is not attempted by
the script.

## The adder

`reproduce.sh OUT adder`; receipts [`Adder/add8.serial.vm.json`](Adder/add8.serial.vm.json),
[`Adder/add8.unthickened.certificate.json`](Adder/add8.unthickened.certificate.json) and
[`Adder/add8.unthickened.trace.json`](Adder/add8.unthickened.trace.json). The complete in-place
carry-lookahead adder on two 8-bit registers, `qclaInPlaceStd(8, 3)`, 36 wires on the canonical labels of one
block; the program runs it at 2,086 bits.

| | Serial lowering | With windows (one layer, one copy) |
|---|---:|---:|
| `.qec` stage (md5) | `77958986ca4592b738c25a12650d8ead` | `2a0b6c263c67620457aa2103792d1785` (5.4 MB) |
| Windows | none | 51 windows of 31 shapes |
| Certificate | | the stage's surgery statements admitted; 31 of 31 systems admitted |
| The windowed stage against the serial one | | 8 gadgets with windows, the same operations (1,134 of them); of the windows' 927 products, 696 residual rows are left out |
| Staged compile | | 422 s, 5.3 GB of heap: a listing of 189,185,998 bytes, md5 `b4edd1328f71222cbf1213eea9ac204e`; 146,477 emitted rows of 33 round units measure their merged rows (C2), 12,593 scheduled segments within every machine service, 12,009 separations of ancilla allocations proved (C5). The compiler's checks of the finished listing are not run (`SYSC_LISTING_CHECKS=off`): with them the compile passed 14 GB in C6's trip check and was stopped |
| **VM runtime bound** | **69,874,880,000 ns** | **18,507,461,000 ns** |
| **VM peak qubits** | 45,152 | **718,214** |
| VM | 2 s | 721 cpu-seconds, with `FORMALRV_VM_STRUCTURE_LIMIT=4000000000` as for the program's pieces (at the default limit of 2,000,000 summary nodes the verdict is `INCONCLUSIVE`) |

So the adder on LP24 passes every stage of the chain too: 3.8 times shorter than the serial adder on the same
basis and 11.6 times shorter than on the baseline's declared basis (215,479,454,000 ns), on 16 times the
qubits. Before the ports of every window shared one part, the compile of the same adder passed 15.5 GB before
it had scheduled; its scheduling now peaks at 5.3 GB. The receipt is
[`Adder/add8.unthickened.vm.json`](Adder/add8.unthickened.vm.json). The same adder on the smaller code, with
windows: 12,855,877,000 ns on 74,798 qubits.

## The whole program

`reproduce.sh OUT full-windows`. On the canonical labels the program's 57,865 wires need 40 blocks, as they do
on all 1,480 labels. The lowering with windows passes at the paper point in 8 minutes: **1,829 windows of 400
shapes**, a 242,717,598-byte stage (md5 `aa754fac077dbeadb5bcaf078df519c4`; 149 MB of it the declarations of the
window systems). A window on a full block has 1,456 products and as many port blocks. No run of blocks repeats
(a register of 2,086 wires is two blocks), so the windows stand one by one.

| Step of the chain | Result on the whole program |
|---|---|
| `.prog` to `.qppm` | the installed logical stage (the baseline's) |
| `.qppm` to `.qec` with windows, residual labels idle | passes: 1,829 windows |
| The windowed stage against the serial one | **121 of 121 gadgets with windows do their serial stage's operations**: 1,704,381 operations, the same as on the smaller code; of the windows' 1,036,538 products, 688,212 residual rows are left out |
| Surgery certificate | **no result**: the check of the stage passed 17 GB on a 24 GB machine and was stopped |
| `.qec` to `.sysprog`, VM | not reached |

The certificate of a window is computed on its whole merged code, here up to 1,457 blocks of 5,278 qubits. That
size, not a refusal, is where this study's whole-program parallel result stops; it is its first open
obligation. The whole program with windows as a compiled listing, through the VM, is the
[smaller code's](../../../CainXuFixedSmallerCode/Resource/Surgery/README.md#the-whole-program-with-windows)
result. The serial listing of the whole program on this basis is validated by all 18 pieces
([the listing](../System/README.md)).

## Scope

The certificate's checks are on the ideal circuit: every window measures exactly its listed products, residual
rows included, keeps the rest of the logical space and has complete frame corrections; the residual rows act on
labels the stage is checked not to use; the comparison with the serial stage says that the windows' products
are the serial merges', each once, read by the same statements; C2 simulates every emitted row; the VM
validates the schedule against the machine's contracts. The obligations of the thickened windows are the hypotheses of a cited
phenomenological theorem at an assumed distance (24 is only an upper bound on LP24's). Fault tolerance is not
this study's question, and nothing here bounds circuit-level faults, names a decoder or accounts for atom loss.
