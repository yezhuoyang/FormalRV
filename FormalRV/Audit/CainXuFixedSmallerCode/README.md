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
[Semantic scope](Semantic/README.md) · [The baseline audit](../CainXu2026/README.md) ·
[The construction](../../../docs/design/CANONICAL_LP_SURGERY.md) ·
[The same study on LP24](../CainXuFixedFixCode/README.md)

## The result

| | CainXu2026 (baseline) | CainXuFixedSmallerCode |
|---|---|---|
| Logical program | `CainXu2026.prog`, `CainXu2026.qppm` | the same: a `use` of `CainXu2026.prog`; the parsed source and the logical stage are the baseline's (Lean, by `rfl`) |
| Code | LP24 `[[5278, 1480, <= 24]]`, a stand-in whose declared representatives are heavy (X on 1,274 sites on average, Z on 398) | LP36 `[[468, 36, 20]]`, canonical basis, every representative of weight 20; the distance 20 is the paper's statement, an input here |
| Blocks for the program's 57,865 logical wires | 40 (211,120 data qubits) | 1,608 (752,544 data qubits) |
| Whole program, serial lowering: runtime bound | 80,178,156,211,480,799,000 ns, 2,541 years (VM, 18 pieces) | 14,920,606,017,535,817,000 ns, 472.8 years: the compiler's schedule, of which the VM has validated six of eight statements and not the exponentiation or the inverse transform, which are 99.9% of it ([the verdict](Resource/System/README.md)) |
| Whole program, serial lowering: peak qubits | 400,371 | 1,473,589 |
| A layer of 12 Toffolis (`qclaInitG(12, ..)`), serial | 41,971,236,000 ns on 45,152 qubits (VM) | 7,562,196,000 ns on 5,188 qubits (VM) |
| The same layer in parallel windows | not constructed | **1,012,911,000 ns on 162,276 qubits** (VM): 9 windows, every one admitted by the surgery certificate with its fault-distance obligations checked. With unthickened windows: 1,021,911,000 ns on 126,348 qubits (VM) |
| An 8-bit carry-lookahead adder (`qclaInPlaceStd(8, 3)`), serial | 215,479,454,000 ns on 45,152 qubits (VM) | 36,602,321,000 ns on 5,188 qubits (VM) |
| The same adder with windows | not constructed | **16,790,525,000 ns on 96,836 qubits** (VM): 42 windows of 26 shapes. With unthickened windows: 16,773,325,000 ns on 74,798 qubits (VM) |
| Whole program with windows | not constructed | lowered to the QEC stage at the paper point (20,168 windows of 312 shapes for 273,284 products) and **admitted by the surgery certificate** (the stage's statements and 312 of 312 window systems); **no listing**: the staged compiler passes 12 GB on that many window statements before it schedules ([what it met](Resource/Surgery/README.md#the-whole-program-with-windows)) |

The paper's parallel layer is 2d = 40 cycles of 1 ms for any number of Toffolis. The constructed layer of 12
takes 25 times that, and the first 240 ms of it are the factory's declared latency
([where the time goes](Resource/Surgery/README.md#the-toffoli-layer)).

## Does the parallel surgery fit the chain

The question of this study since 2026-11-10 (owner): whether the parallel surgery is correct and whether it
passes through every stage of the chain; fault tolerance is not asked.

| Stage | A Toffoli layer and an 8-bit adder | The whole program |
|---|---|---|
| Logical stage (`.qppm`) | cuts of the installed stage | the installed stage, the baseline's by `rfl` |
| Lowering to windows (`.qec`) | passes | passes: 20,168 windows, 12 s |
| Surgery certificate: every window measures exactly its products | passes | passes: every statement and system |
| Staged compiler: the windows as physical rows, each simulated (C2), scheduled | passes | **does not finish**: memory, from the number of window statements |
| Resource VM | `RESOURCE_VALIDATED` | not reached |

So the construction is correct wherever it is checked and fits the chain end to end for the arithmetic it was
built for; the whole program stops at the staged compiler for a reason of size, not of the surgery. The
remedy is in the window pass (a run of blocks as one loop), not in a check.

## What is established, at three levels

**The logical computation.** The logical stage is the baseline's byte for byte, so the baseline's semantic
proofs are this study's ([Semantic scope](Semantic/README.md)). For every window the admission certificate
(`Qec_surgery_certificate`, checks A-S1 to A-S6 and A-T1 to A-T6) establishes on the ideal circuit that the
merged checks commute, that the window measures exactly its listed products, that the rest of the logical space is
preserved, and that the frame corrections are complete. The staged compiler simulates every emitted row against
its merged row (check C2: 9,775 rows of 10 round units in the layer). No Lean theorem covers the lowering from the logical
stage to the windows.

**The fault-tolerant physical implementation.** `Lp_surgery.certify` decides, on the declared rows of each
window, the hypotheses of the paper's distance theorem: elementary connectivity, a length-4 thickening with every
face and cycle, the core hyperedges, augmentation edges in 5 parallel copies, the punctured classical skeleton,
no logical operator on the ancilla (by symplectic rank), and `m >= gamma_A = 4`, `m t = 20 >= d`. The theorem
itself (these hypotheses give a merged code of dressed distance at least `d`) and the theorem that `d` rounds
then give a phenomenological fault distance of at least `d` are cited, not proved here. On the paper's
`[[100, 26, 4]]` toy code an exhaustive search finds no logical operator of weight below 4 in the merged code of
a thickened window, over one block and over two, and finds one when the window is not thickened
(`compiler/test/lp_surgery.ml`). Not established: the code's distance, any circuit-level fault distance (gate
order, hook errors), a decoder, a threshold, atom loss, or the success of a run.

**The resources.** Every number above marked VM is a `RESOURCE_VALIDATED` verdict of the resource VM on a listing
the staged compiler produced, with the window's ancilla, check and bridge qubits, the factory outputs and
workspace, decoders and background maintenance of idle blocks charged. The machine has the baseline's latencies
and permissive capacities; no finite machine is proved to hold the program.

## Which gaps of the baseline audit close

| Gap of the [baseline](../CainXu2026/Resource/README.md) | Here |
|---|---|
| Joint high-rate surgery: no construction for the code | Constructed for canonical lifted-product codes: any logically disjoint set of X and Z products in a block, and products of a data block's label with a port block's, in one window. Certified and VM-validated for single windows, a Toffoli layer and an adder. Not built: a Y factor, the inter-column gadget |
| Logical representatives rely on unpublished work; ours are heavy | Closed for this code: weight 20, generated from the seed and checked by `Code.check_wf` |
| Code, rate and distance premise | An explicit code replaces the premise. Its rate is 7.7%: the program needs 3.6 times the baseline's data qubits. Its distance is still an input |
| Operation zone: its size depends on the joint surgery | Measured per window: a layer of 12 Toffolis holds 162,276 qubits at its peak against 5,188 serially |
| Code protection | Raised from none to the hypotheses of a cited phenomenological theorem, checked window by window |
| Whole-block outputs, factory accounting | Unchanged in kind: a CCZ state arrives as three code blocks, the factory is a machine service with the paper's latency. The paper's injection of a magic state into a block is not constructed |
| Runtime is an adder proxy; effective parallelism; finite-machine feasibility | Open. The whole program with windows is not compiled; the measured adder gains a factor 2.2, because only its Toffoli layers are windows |

## Reproduce

From the repository root, after `lake build nexpr_canon` and the `dune build` lines at the head of the script:

```bash
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR code      # the code from its seed
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR stages    # .prog -> .qppm -> .qec
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR windows   # seven windows: certificate, obligations, compile, VM
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR layer     # the Toffoli layer, serial and windowed
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR adder     # the adder, serial and windowed (about 12 min)
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR layer         # the same with unthickened windows
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR full-windows  # the whole program: lowered, certified
LP_LAYERS=1 LP_COPIES=1 FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR full-compile  # its staged compile, stopped at 12 GB
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR listing   # .qec -> .sysprog (about 3 min, 2.5 GB)
FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh OUT_DIR vm        # the VM on the installed listing, by pieces
dune build --root compiler @test/runtest-lp_canonical @test/runtest-lp_surgery @test/runtest-lp_windows @test/runtest-family_range
lake build FormalRV.Targets.CainXuFixedSmallerCode                                   # the logical stage is the baseline's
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
| [`Semantic/`](Semantic/README.md) | the Lean module that identifies the logical stage with the baseline's |
