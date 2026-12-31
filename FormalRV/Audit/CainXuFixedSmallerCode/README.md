# CainXuFixedSmallerCode: the Cain–Xu program with parallel surgery on an explicit lifted-product code

[FormalRV](../../../README.md) · [Paper audits](../README.md) · [Resource](Resource/README.md) · [Semantic](Semantic/README.md) ·
[Baseline audit](../CainXu2026/README.md) · [The same study on LP24](../CainXuFixedFixCode/README.md)

**Study.** The [Cain–Xu audit](../CainXu2026/README.md) could not test the paper's central premise, parallel Pauli
product measurements on a high-rate block, because no construction existed for its code. This study replaces the
code by one that has a construction, the `[[468, 36, 20]]` canonical lifted-product code (LP36) of Zheng, Zheng,
Jiang and Xu ([arXiv:2607.28605v2](https://arxiv.org/abs/2607.28605)), builds that paper's thickened hypergraph
surgery as explicit physical rows ([the construction](../../../docs/design/CANONICAL_LP_SURGERY.md)), and runs the
unchanged Cain–Xu program ([arXiv:2603.28627](https://arxiv.org/abs/2603.28627), time-efficient RSA-2048 point)
through the same compiler and resource VM. It is a smaller-code variant, not a reproduction of the paper's
machine: the paper's time-efficient architecture names no processing code, and this code's rate is 7.7%, not the
20 to 30% the paper assumes. The question is whether the parallel surgery is correct and passes through every
stage of the chain; fault tolerance is not asked.

**Result.** There is no VM-validated runtime for the whole program. With windows the staged compiler's schedule
ends at 584.8 days on 9.3 million qubits (128 times shorter than the same lowering without windows, 205.4 years),
and the resource VM validates seven of the program's eight statements and the unit the eighth repeats, but has no
verdict on the exponentiation, 393.7 of those days. What the VM does validate (`RESOURCE_VALIDATED`): one lookup
with its addition and unlookup, the unit repeated 506,616 times, **65.5 s on 9.3 million qubits** against
12,762 s serially and the 16.5 s the paper's figure allows; a Toffoli layer and an 8-bit adder with windows; and an
exponentiation of four multiplications with the program's loops. The paper estimates 97 days on about 102,000
atoms. With faults at the stated rates the proved success of a run over the 584.8 days is about 10^-328: no
guarantee.

**State.** The logical stage is the baseline's by `rfl` in Lean, so the baseline's semantic proofs apply; the
success bound under stochastic faults is a Lean theorem at an extrapolated block rate. The code, the window
certificates, the comparison of windowed and serial stages and the fault-distance hypotheses are OCaml checks;
the distance theorems are cited, and the code's distance 20 is the paper's statement, an input here. No finite
machine is proved to hold the program.

## The result

| | CainXu2026 (baseline) | CainXuFixedSmallerCode |
|---|---|---|
| Logical program | `CainXu2026.prog`, `CainXu2026.qppm` | the same: a `use` of `CainXu2026.prog`; the parsed source and the logical stage are the baseline's (Lean, by `rfl`) |
| Code | LP24 `[[5278, 1480, <= 24]]`, declared representatives of 1,274 (`X`) and 398 (`Z`) sites on average | LP36 `[[468, 36, 20]]`, canonical basis, every representative of weight 20 |
| Blocks for the program's 57,865 logical wires | 40 (211,120 data qubits) | 1,608 (752,544 data qubits) |
| Whole program, serial | 2,541 years on 400,371 qubits (VM, 18 pieces) on this study's machine; 4,474 years on the [machine of the seven-audit standard](../CainXu2026/Resource/System/Standard/README.md), where this study is not repeated | 472.8 years on 1,473,589 qubits: the compiler's schedule; the VM validates six of eight statements, not the exponentiation or the inverse transform ([the verdict](Resource/System/README.md)) |
| A layer of 12 Toffolis (`qclaInitG(12, ..)`), serial | 41,971,236,000 ns on 45,152 qubits (VM) | 7,562,196,000 ns on 5,188 qubits (VM) |
| The same layer in parallel windows | not constructed | **1,012,911,000 ns on 162,276 qubits** (VM): 9 windows, each admitted by the surgery certificate with its fault-distance obligations checked. Unthickened: 1,021,911,000 ns on 126,348 qubits (VM) |
| An 8-bit carry-lookahead adder (`qclaInPlaceStd(8, 3)`), serial | 215,479,454,000 ns on 45,152 qubits (VM) | 36,602,321,000 ns on 5,188 qubits (VM) |
| The same adder with windows | not constructed | **12,882,677,000 ns on 96,836 qubits** (VM): 51 windows of 31 shapes. Unthickened: 12,855,877,000 ns on 74,798 qubits (VM) |
| One lookup with its addition and unlookup | | **65.5 s on 9.3 million qubits** (VM, as a program of its own) against 12,762 s serially: 32.5 s the lookup, 23.4 s the addition (7,690 s serially), 9.7 s the unlookup ([the table lookup](Resource/Surgery/README.md#the-table-lookup)) |
| Whole program with windows (unthickened) | not constructed | lowered (35,088 windows of 968 shapes for 423,752 products), certified, compared with its serial stage and compiled to a listing of 492 MB whose schedule ends at 50,528,818,244,291,000 ns (584.8 days); **no VM verdict on the exponentiation** ([the chain](Resource/Surgery/README.md#the-whole-program-with-windows)) |
| A run succeeds, without faults | at least 0.9897 (Lean, `success_probability_printed`) | the same theorem: the logical stage is the baseline's |
| A run succeeds, with faults at the stated rates | Λ = 57,925 over the 4,474 years: at least 10^-25,157 | Λ = 754.70 over the 584.8 days: at least exp(−754.71) · 0.9897, about 10^-328 (Lean, `sc_budget`, `success_at_windows`), with the block's rate extrapolated from the Cain–Xu paper's fit for its own code of distance 20, 3.17·10⁻¹² per block and cycle ([the budget](Resource/Runtime/README.md)) |

## Does the parallel surgery fit the chain

| Stage | A Toffoli layer and an 8-bit adder | The whole program |
|---|---|---|
| Logical stage (`.qppm`) | cuts of the installed stage | the installed stage, the baseline's by `rfl` |
| Lowering to windows (`.qec`) | passes | passes: 35,088 windows in 18,495 statements |
| Surgery certificate: every window measures exactly its products | passes | passes: every statement and 968 of 968 systems |
| The windowed stage against the serial stage: the same logical operations | passes | passes: 102 of 102 gadgets with windows |
| Staged compiler: the windows as physical rows, each simulated (C2), scheduled | passes; the trip check lists the pairs it does not prove apart ([263,215 on the adder](Resource/Surgery/README.md#the-same-cuts-with-unthickened-windows)), which are the VM's to judge | passes: 2,479,105 rows of 1,238 round units simulated, 1,467 units scheduled; the checks of the finished listing and the allocation check not run (memory) |
| Resource VM | `RESOURCE_VALIDATED` | `RESOURCE_VALIDATED` on 7 of 8 statements and on the unit the eighth repeats; **no verdict on the exponentiation**: its walk is not run on this listing, and on the listing before it was stopped at 16 GB after 56.9 cpu-hours without a verdict |

## Gaps found

| Gap | Size | Cause | Evidence |
|---|---|---|---|
| A step of the exponentiation against the paper | 65.5 s where the paper's figure allows 16.5 s | The table lookup is 50% of a step (39% the table write alone), the addition 36%, the unlookup 15%: once Toffoli layers are parallel, the lookups' products of high weight are the bottleneck | [what the windows change](Resource/Surgery/README.md#what-the-windows-change) |
| Qubits | 9.3 million in a step, more than 90 times the paper's 102,000 atoms | The code's rate (1.45 million qubits for the 57,865 wires at rest); three whole blocks for the `\|CCZ>` state of every Toffoli of a loop of 1,160, one logical qubit of 36 used in each; the windows' ancilla systems | [the qubits](Resource/Surgery/README.md#the-qubits) |
| A parallel Toffoli layer | 1.01 s for a layer of 12, 25 times the paper's 2d = 40 cycles of 1 ms | The first 240 ms are the factory's declared latency | [the Toffoli layer](Resource/Surgery/README.md#the-toffoli-layer) |
| What windows do not change | 191.1 of the 584.8 days | The coset preparations and the inverse Fourier transform of the baseline's program | [what the windows change](Resource/Surgery/README.md#what-the-windows-change) |
| The baseline's machine | does not admit the parallel schedule | Its classical-data bandwidth is a placeholder of 10^6 bits/µs; the maintenance of 1,608 blocks holds 69% of it and a window layer over a 2,086-bit register reads more than the rest. The whole program is compiled with the three bandwidths lifted | [inputs](Resource/Inputs/README.md) |
| Fault tolerance | no useful success bound | The block's rate is extrapolated, not simulated; the whole program's windows are unthickened, and the table's product goes through the canonical extractor without its thickening | [the budget](Resource/Runtime/README.md) |
| Our tools | the certificate, the compiler and the VM do not follow a record from the merge that writes it to the frame that reads it | `window_trace` compares the windowed stage with the serial stage on every logical qubit and outcome; it refused an earlier windowed adder that all three had passed. The fan-out of the coset preparations is still a family merge the compiler does not simulate; it prints a side condition | [what the compile needed](Resource/Surgery/README.md#what-the-compile-needed) |

Not built: a Y factor, the inter-column gadget, a product selected by an outcome in a thickened window, and a magic
state delivered into labels of a block. A window whose products are each taken or not by a measured bit is a
construction of this study, which neither paper gives; it is built unthickened.

## What is established

- **The logical computation.** The logical stage is the baseline's byte for byte, so the baseline's semantic
  proofs are this study's. For every window the admission certificate (`Qec_surgery_certificate`, checks A-S1 to
  A-S6 and A-T1 to A-T7) establishes on the ideal circuit that the window measures exactly its listed products,
  preserves the rest of the logical space and has complete frame corrections; the staged compiler simulates every
  emitted row (C2), and `Qec_window_trace` compares each windowed gadget with its serial stage. No Lean theorem
  covers the lowering to windows ([what no Lean theorem covers](Semantic/README.md#what-no-lean-theorem-covers)).
- **The fault-tolerant physical implementation.** `Lp_surgery.certify` decides on each window's declared rows the
  hypotheses of the paper's distance theorem (a length-4 thickening, augmentation edges in 5 copies, no logical
  operator on the ancilla, `m >= gamma_A = 4`, `m t = 20 >= d`); that theorem and the phenomenological fault
  distance of `d` rounds are cited, not proved. On the paper's `[[100, 26, 4]]` toy code an exhaustive search
  finds no logical operator of weight below 4 in a thickened window's merged code and finds one without the
  thickening (`compiler/test/qppm_to_qec/lp_surgery_tests.ml`). Not established: the code's distance, a circuit-level fault distance,
  a decoder, a threshold, atom loss, a simulated logical error rate, or a useful success bound.
- **The resources.** Every number marked VM is a `RESOURCE_VALIDATED` verdict on a listing the staged compiler
  produced, with the windows' ancilla, check and bridge qubits, factory outputs and workspace, decoders and the
  background maintenance of idle blocks charged, on the baseline's machine (`CainXu2026/Resource/System/Full`, its
  latencies and permissive capacities; for the whole program with windows, its three bandwidths lifted).

## Which gaps of the baseline audit close

| Gap of the [baseline](../CainXu2026/Resource/README.md) | Here |
|---|---|
| Joint high-rate surgery: no construction for the code | Constructed for canonical lifted-product codes: any logically disjoint set of X and Z products in a block, and products of a data block's label with a port block's, in one window. Certified and VM-validated for single windows, a Toffoli layer and an adder; compiled for the whole program |
| Logical representatives rely on unpublished work; ours are heavy | Closed for this code: weight 20, generated from the seed and checked by `Code.check_wf` |
| Code, rate and distance premise | An explicit code replaces the premise. Its rate is 7.7%: the program needs 3.6 times the baseline's data qubits. Its distance is still an input |
| Operation zone: its size depends on the joint surgery | Measured per window: a layer of 12 Toffolis holds 162,276 qubits at its peak against 5,188 serially |
| Code protection | Raised from none to the hypotheses of a cited phenomenological theorem, checked window by window |
| Whole-block outputs, factory accounting | Unchanged in kind: a `\|CCZ>` state arrives as three code blocks, and the factory is a machine service with the paper's latency |
| Runtime is an adder proxy; effective parallelism; finite-machine feasibility | Measured on the whole program for this code: an addition of 2,086 bits is 329 times shorter with windows, the program 128 times. No finite machine is proved to hold it: the windowed schedule needs more classical bandwidth than the baseline machine states, and one lookup with its addition holds 9.3 million qubits against the serial program's 1.5 million |

## Layout

| Path | What it is |
|---|---|
| `CainXuFixedSmallerCode.prog/` | The source: one line, a `use` of `CainXu2026.prog` |
| `CainXuFixedSmallerCode.qppm/` | Its logical Pauli product measurements (joined md5 `fe4056ef881c3e63d5d2e3d7c235ca2d`, the baseline's) |
| `CainXuFixedSmallerCode.qec/` | Its serial lowering to LP36 blocks (md5 `9c5e38441ef912c8d93db55404a67f41`) |
| `CainXuFixedSmallerCode.sysprog/` | The timed listing of the serial lowering at the paper point (md5 `d34576ae03f23a2b9e565a588f74fbb8`, 7.7 MB). The windowed stage (27 MB) and listing (492 MB) are not installed; their receipts name them by md5 and the script makes them again |
| [`Resource/`](Resource/README.md) | Findings; [code and machine inputs](Resource/Inputs/README.md); [surgery windows, the lookup and the whole program](Resource/Surgery/README.md); [the serial listing](Resource/System/README.md); [the success of a run](Resource/Runtime/README.md); the reproduction script |
| [`Semantic/`](Semantic/README.md) | The Lean modules: the logical stage is the baseline's, and the budget of a run with windows under stochastic faults |

## Reproduce

From the repository root, after `lake build nexpr_canon` and the `dune build` lines at the head of the script.
Each step compares what it makes with the installed stage or stops at the first verdict that is not
`RESOURCE_VALIDATED`.

```
S=FormalRV/Audit/CainXuFixedSmallerCode/Resource/Tools/reproduce.sh
$S OUT_DIR code                                   # the code from its seed
$S OUT_DIR stages                                 # .prog -> .qppm -> .qec
$S OUT_DIR listing                                # .qec -> .sysprog (about 3 min, 2.5 GB)
$S OUT_DIR vm                                     # the VM on the installed listing, by pieces
$S OUT_DIR windows                                # seven windows: certificate, obligations, compile, VM
$S OUT_DIR layer                                  # the Toffoli layer, serial and windowed
$S OUT_DIR adder                                  # the adder, serial and windowed (about 12 min)
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR capacity       # 720 Toffolis: the baseline machine refuses, the lifted one validates
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR lookup         # a lookup, a phase grid, a layer of 36 Toffolis, an 8-bit addition, an unlookup (25 min)
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR modexp         # an exponentiation of four multiplications with the program's loops
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR step           # one lookup with its addition and unlookup at the paper point (50 min, 10 GB)
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR full-windows   # the whole program: lowered, certified, compared (5 min, 9 GB)
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR full-compile   # its listing (about 3 h, a heap of 10.5 GB); STAGE=reference for the serial stage's
LP_LAYERS=1 LP_COPIES=1 $S OUT_DIR full-vm        # the VM on that listing, by pieces; STAGE=reference likewise
dune build --root compiler @test/qec_admission/runtest-lp_canonical_tests @test/qppm_to_qec/runtest-lp_surgery_tests @test/qec_to_sys/runtest-lp_windows @test/qec_to_sys/runtest-family_range @test/qppm_to_qec/runtest-split_residues_tests @test/qec_to_sys/runtest-cat_labels
lake build FormalRV.Targets.CainXuFixedSmallerCode
```

The budget of a run from the stage's locations is the `export_hierarchy.exe --expected-attempts` command of
[Runtime](Resource/Runtime/README.md).
