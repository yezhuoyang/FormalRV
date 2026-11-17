# CainXuFixedSmallerCode: the Cain–Xu program on an explicit canonical lifted-product code

**The Cain–Xu audit could not test the paper's central premise, parallel Pauli product measurements on a
high-rate block, because no construction existed for its code. This study replaces the code by one that has a
construction, the `[[468, 36, 20]]` canonical lifted-product code of Zheng, Zheng, Jiang and Xu
([arXiv:2607.28605v2](https://arxiv.org/abs/2607.28605)), builds that paper's thickened hypergraph surgery as
explicit physical rows, and runs the unchanged Cain–Xu program
([arXiv:2603.28627](https://arxiv.org/abs/2603.28627), time-efficient RSA-2048 point) through the same compiler
and resource VM.** It is an authorized smaller-code variant (the owner's brief of 2026-11-09), not a
reproduction of the paper's machine: the paper's time-efficient architecture names no processing code, and this
code's rate is 7.7%, not the 20 to 30% the paper assumes.

[Resource findings](Resource/README.md) · [Code and machine inputs](Resource/Inputs/README.md) ·
[Surgery windows](Resource/Surgery/README.md) · [The serial listing](Resource/System/README.md) ·
[Success of a run](Resource/Runtime/README.md) · [Semantic scope](Semantic/README.md) ·
[The baseline audit](../CainXu2026/README.md) ·
[The construction](../../../docs/design/CANONICAL_LP_SURGERY.md) ·
[The same study on LP24](../CainXuFixedFixCode/README.md)

## The result

| | CainXu2026 (baseline) | CainXuFixedSmallerCode |
|---|---|---|
| Logical program | `CainXu2026.prog`, `CainXu2026.qppm` | the same: a `use` of `CainXu2026.prog`; the parsed source and the logical stage are the baseline's (Lean, by `rfl`) |
| Code | LP24 `[[5278, 1480, <= 24]]`, a stand-in whose declared representatives are heavy (X on 1,274 sites on average, Z on 398) | LP36 `[[468, 36, 20]]`, canonical basis, every representative of weight 20; the distance 20 is the paper's statement, an input here |
| Blocks for the program's 57,865 logical wires | 40 (211,120 data qubits) | 1,608 (752,544 data qubits) |
| Whole program, serial lowering: runtime bound | 80,178,156,211,480,799,000 ns, 2,541 years (VM, 18 pieces) on this study's machine, the baseline's latencies of `System/Full`. On the machine of the audits' standard the baseline of record is 141,174,472,738,582,350,950 ns, 4,474 years ([the standard machine](../CainXu2026/Resource/System/Standard/README.md)); this study is not repeated on it | 14,920,606,017,535,817,000 ns, 472.8 years: the compiler's schedule, of which the VM has validated six of eight statements and not the exponentiation or the inverse transform, which are 99.9% of it ([the verdict](Resource/System/README.md)) |
| Whole program, serial lowering: peak qubits | 400,371 | 1,473,589 |
| A layer of 12 Toffolis (`qclaInitG(12, ..)`), serial | 41,971,236,000 ns on 45,152 qubits (VM) | 7,562,196,000 ns on 5,188 qubits (VM) |
| The same layer in parallel windows | not constructed | **1,012,911,000 ns on 162,276 qubits** (VM): 9 windows, every one admitted by the surgery certificate with its fault-distance obligations checked. With unthickened windows: 1,021,911,000 ns on 126,348 qubits (VM) |
| An 8-bit carry-lookahead adder (`qclaInPlaceStd(8, 3)`), serial | 215,479,454,000 ns on 45,152 qubits (VM) | 36,602,321,000 ns on 5,188 qubits (VM) |
| The same adder with windows | not constructed | **12,882,677,000 ns on 96,836 qubits** (VM): 51 windows of 31 shapes. With unthickened windows: 12,855,877,000 ns on 74,798 qubits (VM) |
| **Whole program with windows** (unthickened) | not constructed | **compiled: 35,088 windows of 968 shapes for 423,752 products, a listing of 492 MB, of which the VM validates seven of the eight statements and, of the exponentiation, the unit it repeats; the VM's walk of the whole exponentiation is not run on this listing (on the listing before it gave no verdict: it was stopped at 16 GB of memory after 56.9 cpu-hours), and an exponentiation of four multiplications with the program's loops is validated. The schedule ends at 50,528,818,244,291,000 ns, 584.8 days (1.60 years), against 205.4 years for the same lowering without windows, on 9.3 million qubits against 1.47 million** ([the chain, step by step](Resource/Surgery/README.md#the-whole-program-with-windows)) |
| An addition of 2,086 bits inside it | | **23.4 s** against 7,690 s lowered serially: a layer of 2,085 Toffolis is 0.67 s against 661 s |
| One lookup with its addition and unlookup, the unit repeated 506,616 times | | **65.5 s on 9.3 million qubits** (VM, as a program of its own) against 12,762 s lowered serially: 32.5 s the lookup, 23.4 s the addition, 9.7 s the unlookup ([the table lookup](Resource/Surgery/README.md#the-table-lookup)) |
| A run succeeds, without faults | at least 0.9897 (Lean, `success_probability_printed`) | the same theorem: the logical stage is the baseline's |
| A run succeeds, with faults at the stated rates | Λ = 57,925 over the 4,474 years: at least 10^-25,157, no guarantee | **Λ = 754.70 over the 584.8 days with windows: at least exp(−754.71) · 0.9897, about 10^-328, no guarantee** (Lean, `sc_budget`, `success_at_windows`). The block's rate is not published or simulated: it is extrapolated by the Cain–Xu paper's fit for its code of distance 20, 3.17·10⁻¹² per block and cycle. Over the serial reference's 205.4 years Λ = 33,542 ([the budget, row by row](Resource/Runtime/README.md)) |

The paper's parallel layer is 2d = 40 cycles of 1 ms for any number of Toffolis. The constructed layer of 12
takes 25 times that, and the first 240 ms of it are the factory's declared latency
([where the time goes](Resource/Surgery/README.md#the-toffoli-layer)). The whole program is 128 times shorter
with windows. On 10 November it was 2.2 times shorter (218.9 years): 97.9% of a windowed step was the table
lookup, which is not Toffoli layers but products of high weight, then measured a bit at a time, and
controlled-NOTs one at a time. From 11 November the products went through a cat state, and the lookup's copy
tree and the unlookup's phase grid are windows (1,947.5 days, 56 times shorter). Since 12 November the loop
over the table's addresses is cut into the loops of its commuting groups, so that all but the products are
layers, and the two ancillas of a Toffoli's fix-up are measured together (1,248.9 days, 87 times shorter).
Since 13 November the three fix-ups of a layer do not wait for one another, a layer's wait for its states
overlaps the layer before it, and the release of the address products is cut (785.0 days, 133 times shorter);
then the table's products go through the code's canonical extractor, the paper's gadget for such a product,
in place of the cat, a layer of more Toffolis than the machine has factories is loops of that many, and a
block is held from its first use to its last (642.2 days, 157 times shorter than its serial reference of
275.5 years)
([the table lookup](Resource/Surgery/README.md#the-table-lookup)). The extractor is built without its
thickening against measurement errors. Since 14 November a fix-up of a Toffoli is the paper's: one ancilla,
its two products measured when the outcome that selects it is 1, in a window whose products are each under
a measured bit; that ancilla is a label of a block that trips share; and the two levels of a pair of the
carry tree are one gadget (584.8 days on 9.3 million qubits; 128 times shorter than a serial reference that
has the paper's fix-up too and is 205.4 years)
([the fix-up under its outcome](Resource/Surgery/README.md#a-fix-up-under-its-outcome-its-ancilla-in-a-shared-block-and-two-levels-side-by-side-14-november)).
Neither paper constructs a window whose products are chosen by outcomes; what is built is the unthickened
one. The paper's estimate for this program is 97 days on about 102,000
atoms; of the 584.8 days here, 393.7 are the exponentiation and 191.1 the coset preparations and the inverse
Fourier transform of the baseline's program, which windows do not change
([what the windows change](Resource/Surgery/README.md#what-the-windows-change)). A step is 65.5 s where the
paper's figure allows 16.5 s, and the step's 9.3 million qubits are more than 90 times the paper's atoms:
the code's rate (1.45 million for the program's 57,865 wires at rest), three whole blocks for the `|CCZ>`
state of every Toffoli of a loop of 1,160, each block used for one of its 36 logical qubits, and the windows'
ancilla systems
([the qubits](Resource/Surgery/README.md#the-qubits)).

## Does the parallel surgery fit the chain

The question of this study since 2026-11-10 (owner): whether the parallel surgery is correct and whether it
passes through every stage of the chain; fault tolerance is not asked. The whole RSA-2048 program was then made
to go through.

| Stage | A Toffoli layer and an 8-bit adder | The whole program |
|---|---|---|
| Logical stage (`.qppm`) | cuts of the installed stage | the installed stage, the baseline's by `rfl` |
| Lowering to windows (`.qec`) | passes | passes: 35,088 windows in 18,495 statements |
| Surgery certificate: every window measures exactly its products | passes | passes: every statement and 968 of 968 systems |
| The windowed stage against the serial stage: the same logical operations | passes | passes: 102 of 102 gadgets with windows |
| Staged compiler: the windows as physical rows, each simulated (C2), scheduled | passes: no check refuses; the trip check lists the pairs it does not prove apart ([263,215 on the adder](Resource/Surgery/README.md#the-same-cuts-with-unthickened-windows)), which are the VM's to judge | **passes**: 2,479,105 rows of 1,238 round units simulated, 1,467 units scheduled; the table's product simulated at its first 80 bits and its emission read gate by gate; the checks of the finished listing not run (memory), nor the allocation check (as for the baseline) |
| Resource VM | `RESOURCE_VALIDATED` | `RESOURCE_VALIDATED` on 7 of 8 statements and on the unit the eighth repeats; **no verdict on the exponentiation**: its walk is not run on this listing and gave none on the listing before, where it was stopped at 16 GB of memory after 56.9 cpu-hours, still in the first of the 303 pairs of multiplications (the VM walks the unit once and then cuts the loop over a pass's steps where the multiplier's window changes block), and the serial listing has none either; an exponentiation of four multiplications with the program's loops is validated |

Ten things came out of making it go through
([the account](Resource/Surgery/README.md#what-the-compile-needed)):

- **The first adder with windows was a wrong program, and three checkers had passed it.** The frames of the
  carry tree's P and C levels kept reading the record bands of merges that had moved into windows. The
  certificate checks each window, the compiler each row, the VM the schedule; none follows a record from its
  writer to its reader. A fourth check now does (`window_trace`: the windowed stage does the serial stage's
  logical operations on every qubit and outcome); it found this, and a second defect on a layout this study
  does not use. The pass is fixed and every windowed receipt here is regenerated.
- **The baseline's machine does not admit the parallel schedule.** Its classical-data bandwidth is a
  placeholder of 10^6 bits/µs; the maintenance of this code's 1,608 blocks holds 69% of it, and one layer of
  windows over a 2,086-bit register reads more than the rest at once. The whole program is compiled on that
  machine with its three bandwidths lifted ([inputs](Resource/Inputs/README.md)).
- **Parallel Toffoli layers are not the program's bottleneck once they exist.** On 10 November the table
  lookup was 97.9% of a step. Lowered another way since
  ([the table lookup](Resource/Surgery/README.md#the-table-lookup)), it is 50% of a step of 65.5 s (39% the
  writing of the table alone), the addition 36% and the unlookup 15%.
- **No layer of Toffolis overlapped the one before it, and not for the reason first given.** Until 12 November
  each of the adder's 86 layers took 0.63 to 0.87 s whatever its size, 240 ms of it the wait for its `|CCZ>`
  states, and the layers followed one another. The note of 12 November put that on the calls' ancilla frame.
  The cause was a helper of the staged compiler: a frame update on a wire whose label is computed was passed
  the width of its record band, which made its classical demand unknown, and a gadget of unknown demand is
  never placed beside another. With the helper of its band's width a layer starts 0.12 to 0.56 s after the one
  before it ([where a layer's time is](Resource/Surgery/README.md#five-cuts)).
- **The time was bought with qubits.** 21.4 million on 12 November and 31.4 million with the first batch of
  13 November: the blocks of a layer's three fix-ups are live together, and the VM counts the peaks of the
  layers in flight together. 23.0 million with a layer in loops of the factories' size and a block held
  from its first use to its last; 9.3 million since a fix-up has one ancilla in a block that trips share,
  where it had two blocks of its own.
- **A fix-up under its outcome costs time in the addition.** It waits for the outcome, where the two-ancilla
  form measured with the data beside the layer's legs: a carry tree is 10.9 s where the paired levels with
  that form gave 9.3 s (a step of 69.1 s on 23.0 million qubits). The step is shorter all the same, since the
  unlookup's phase grid and release are fix-ups under outcomes too.
- **The VM walks the exponentiation's loops at a small size.** An exponentiation of four multiplications with
  the program's loops is validated, the VM walking the lookup with its addition twice for 144 calls. It was
  first refused: frame updates of the table write are under bits of the table, and where the write is a loop
  over the addresses the loop over a multiplication's steps had those bits in its step, which the VM refuses
  for a table given by its bounds. A span now charges a table bit as set (`bit-slots`). The whole program's
  listing never had such a step ([the verdict](Resource/Surgery/README.md#the-vms-verdict)).
- **The carry tree's paired levels needed a window of their own.** They were written as one sweep on 13
  November and still ran one after the other: in the program's addition the regions of two levels meet
  inside a block, and two windows of two gadgets on one block at once are one window with the products of
  both. That joint window is built: a pair is one gadget and spans what its longer level does, but for the
  first pair of a sweep, whose states together exceed the factories
  ([the account](Resource/Surgery/README.md#a-fix-up-under-its-outcome-its-ancilla-in-a-shared-block-and-two-levels-side-by-side-14-november)).
- **The comparison with the serial stage had read two of a call's frame bases as arguments.** It showed on
  the first gadget with windows that also calls gadgets with windows (12 November), and is fixed
  ([the account](Resource/Surgery/README.md#the-windowed-stage-against-the-serial-stage)).
- **A check that had not run.** The staged compiler's simulation of the table's product never ran on the
  listing of 10 November: on a gadget copy with the word width pinned the product's mask does not evaluate, and
  the compiler printed a side condition and went on. It runs now for the table write; the fan-out of the coset
  preparations is still compiled that way ([the account](Resource/Surgery/README.md#what-the-compile-needed)).

## What is established, at three levels

**The logical computation.** The logical stage is the baseline's byte for byte, so the baseline's semantic
proofs are this study's ([Semantic scope](Semantic/README.md)). For every window the admission certificate
(`Qec_surgery_certificate`, checks A-S1 to A-S6 and A-T1 to A-T7) establishes on the ideal circuit that the
merged checks commute, that the window measures exactly its listed products, that the rest of the logical space is
preserved, and that the frame corrections are complete. The staged compiler simulates every emitted row against
its merged row (check C2: 6,862 rows of 7 round units in the layer, 2,479,105 of 1,238 in the whole program). The
windowed stage of every gadget is compared with its serial stage (`Qec_window_trace`): the same measurements,
preparations, frame updates and record reads on every logical qubit and outcome, in the same order where two of
them share one. No Lean theorem covers the lowering from the logical stage to the windows.

**The fault-tolerant physical implementation.** `Lp_surgery.certify` decides, on the declared rows of each
window, the hypotheses of the paper's distance theorem: elementary connectivity, a length-4 thickening with every
face and cycle, the core hyperedges, augmentation edges in 5 parallel copies, the punctured classical skeleton,
no logical operator on the ancilla (by symplectic rank), and `m >= gamma_A = 4`, `m t = 20 >= d`. The theorem
itself (these hypotheses give a merged code of dressed distance at least `d`) and the theorem that `d` rounds
then give a phenomenological fault distance of at least `d` are cited, not proved here. On the paper's
`[[100, 26, 4]]` toy code an exhaustive search finds no logical operator of weight below 4 in the merged code of
a thickened window, over one block and over two, and finds one when the window is not thickened
(`compiler/test/lp_surgery.ml`). Not established: the code's distance, any circuit-level fault distance (gate
order, hook errors), a decoder, a threshold, atom loss, a simulated logical error rate of the block or of a
window, or a useful bound on the success of a run: with the block's rate extrapolated, the proved bound for the
run with windows is about 10^-328 ([the budget](Resource/Runtime/README.md)).

**The resources.** Every number above marked VM is a `RESOURCE_VALIDATED` verdict of the resource VM on a listing
the staged compiler produced, with the window's ancilla, check and bridge qubits, the factory outputs and
workspace, decoders and background maintenance of idle blocks charged. The machine has the baseline's latencies
and permissive capacities, those of `CainXu2026/Resource/System/Full` before the audits' standard machine; no
finite machine is proved to hold the program, and the study is not repeated on the standard machine.

## Which gaps of the baseline audit close

| Gap of the [baseline](../CainXu2026/Resource/README.md) | Here |
|---|---|
| Joint high-rate surgery: no construction for the code | Constructed for canonical lifted-product codes: any logically disjoint set of X and Z products in a block, and products of a data block's label with a port block's, in one window. Certified and VM-validated for single windows, a Toffoli layer and an adder, and compiled for the whole program. One product of high weight (a table's fan-out) through the code's canonical extractor, without its thickening. A window whose products are each taken or not by a measured bit, unthickened: a construction of this study, which neither paper gives. Not built: a Y factor, the inter-column gadget, a selected product in a thickened window, a magic state delivered into labels of a block |
| Logical representatives rely on unpublished work; ours are heavy | Closed for this code: weight 20, generated from the seed and checked by `Code.check_wf` |
| Code, rate and distance premise | An explicit code replaces the premise. Its rate is 7.7%: the program needs 3.6 times the baseline's data qubits. Its distance is still an input |
| Operation zone: its size depends on the joint surgery | Measured per window: a layer of 12 Toffolis holds 162,276 qubits at its peak against 5,188 serially |
| Code protection | Raised from none to the hypotheses of a cited phenomenological theorem, checked window by window |
| Whole-block outputs, factory accounting | Unchanged in kind: a CCZ state arrives as three code blocks, the factory is a machine service with the paper's latency. The paper's injection of a magic state into a block is not constructed |
| Runtime is an adder proxy; effective parallelism; finite-machine feasibility | Measured on the whole program for this code: an addition of 2,086 bits gains a factor 179, the program a factor 2.2, because the table lookups are not Toffoli layers (products of high weight, measured a bit at a time). No finite machine is proved to hold it: the windowed schedule needs more classical bandwidth than the baseline machine states, and one lookup with its addition holds 19.4 million qubits against the serial program's 1.5 million |

## Reproduce

From the repository root, after `lake build nexpr_canon` and the `dune build` lines at the head of the script:

```bash
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR code      # the code from its seed
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR stages    # .prog -> .qppm -> .qec
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR windows   # seven windows: certificate, obligations, compile, VM
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR layer     # the Toffoli layer, serial and windowed
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR adder     # the adder, serial and windowed (about 12 min)
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR layer         # the same with unthickened windows
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR capacity      # 720 Toffolis: the baseline machine refuses, the lifted one validates
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR lookup        # a table lookup, a phase grid, a layer of 36 Toffolis, an addition of 8 bits and an unlookup, serial and windowed (25 min); OLD=1, OLD=2, OLD=3 for the recipes of 10, 11 and 12 November
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR step          # one lookup with its addition and unlookup at the paper point (50 min, 10 GB)
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR full-windows  # the whole program: lowered, certified, compared with its serial stage (5 min, 9 GB)
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR full-compile  # its listing (57 min, a heap of 9 GB); STAGE=reference for the serial stage's (5 min)
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR full-vm       # the VM on that listing, by pieces; STAGE=reference likewise
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR listing   # .qec -> .sysprog (about 3 min, 2.5 GB)
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR vm        # the VM on the installed listing, by pieces
dune build --root compiler @test/runtest-lp_canonical @test/runtest-lp_surgery @test/runtest-lp_windows @test/runtest-family_range @test/runtest-split_residues @test/runtest-cat_labels
lake build FormalRV.Targets.CainXuFixedSmallerCode                                   # the logical stage is the baseline's; the budget of a run with windows
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . OUT.json --system-runtime FormalRV/Audit/CainXuFixedSmallerCode/Resource/Runtime/CainXuFixedSmallerCode 50528818244291000 "the whole program with windows" FormalRV/Audit/CainXuFixedSmallerCode/Resource/Runtime/CainXuFixedSmallerCode   # the budget from the stage's locations
```

Each step compares what it makes with the installed stage or stops at the first verdict that is not
`RESOURCE_VALIDATED`.

## What is in this folder

| Path | What it is |
|---|---|
| `CainXuFixedSmallerCode.prog/` | the source: one line, a `use` of `CainXu2026.prog` |
| `CainXuFixedSmallerCode.qppm/` | its compilation to logical Pauli product measurements (md5 `fe4056ef881c3e63d5d2e3d7c235ca2d`, the baseline's) |
| `CainXuFixedSmallerCode.qec/` | its serial lowering to LP36 blocks (md5 `9c5e38441ef912c8d93db55404a67f41`) |
| `CainXuFixedSmallerCode.sysprog/` | the timed listing of the serial lowering at the paper point (md5 `d34576ae03f23a2b9e565a588f74fbb8`, 7.7 MB) |
| [`Resource/`](Resource/README.md) | findings, inputs, the windows' evidence, the listing's verdict, the reproduction script |
| [`Semantic/`](Semantic/README.md) | the Lean modules: the logical stage is the baseline's, and the budget of a run with windows under stochastic faults |
