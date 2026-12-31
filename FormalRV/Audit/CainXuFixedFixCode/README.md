# CainXuFixedFixCode: the Cain–Xu program on LP24 with its canonical logical basis

[FormalRV](../../../README.md) · [Paper audits](../README.md) · [Resource](Resource/README.md) · [Semantic](Semantic/README.md) ·
[Baseline audit](../CainXu2026/README.md) · [The same study on a smaller code](../CainXuFixedSmallerCode/README.md)

**Study.** A variant of the [Cain–Xu audit](../CainXu2026/README.md), which runs the program on LP24
`[[5278, 1480, <= 24]]` with declared logical representatives of up to 1,672 sites and no parallel surgery. This
study keeps the code, the machine and the program, and changes only the logical basis, to the canonical basis of
Zheng, Zheng, Jiang and Xu ([arXiv:2607.28605v2](https://arxiv.org/abs/2607.28605)), whose criterion the exact
LP24 seed satisfies. The canonical representatives have 120 to 126 sites, and they are the operators that
paper's thickened hypergraph surgery measures in parallel ([the construction](../../../docs/design/CANONICAL_LP_SURGERY.md)).
The question is whether that parallel surgery is correct and passes through every stage of the chain; fault
tolerance is not asked.

**Result.** The whole program lowered serially on the new basis is validated by the resource VM at
**1,013.9 years (31,994,620,134,287,322,000 ns) on 403,776 qubits**, against 2,541 years for the baseline's basis
on the same machine (the baseline's `System/Full`, not the machine of the seven-audit standard): 2.5 times
shorter. With parallel windows, a Toffoli layer and an 8-bit adder pass every stage to a VM verdict. The whole
program with windows has no System result: it is lowered and compared with its serial stage, but its surgery
certificate passed 17 GB and was stopped, so it has no certificate and no listing.

**State.** The logical stage is the baseline's by `rfl` in Lean, so the baseline's semantic theorems apply. The
canonical basis, the window certificates, the comparison of windowed and serial stages and the fault-distance
hypotheses are OCaml checks; the distance theorem is cited, and 24 remains an upper bound on LP24's distance.

## The result

| | CainXu2026 (baseline) | CainXuFixedFixCode |
|---|---|---|
| Logical program | `CainXu2026.prog`, `CainXu2026.qppm` | the same: a `use` of `CainXu2026.prog`; the parsed source and the logical stage are the baseline's (Lean, by `rfl`) |
| Code | LP24, its declared basis: `Z` rows of 128 to 890 sites (mean 398), `X` rows of 182 to 1,672 (mean 1,274) | LP24, the same checks; canonical basis: 1,456 pairs of 120 to 126 sites, 24 residual pairs |
| The canonical-basis criterion on the exact seed | not examined | holds: `rank B(A) = 271`; 31 of 35 pivot choices are admissible; the pivot block is not invertible, which leaves the residual sector |
| Whole program, serial: runtime bound | 80,178,156,211,480,799,000 ns, 2,541 years (VM, 18 pieces) | **31,994,620,134,287,322,000 ns, 1,013.9 years** (VM, 18 pieces, every one validated) |
| Whole program, serial: peak qubits | 400,371 | 403,776 |
| A layer of 12 Toffolis, serial | 41,971,236,000 ns on 45,152 qubits | 14,206,020,000 ns on 45,152 qubits |
| A whole column in one window: 364 `Z` measurements | not constructed | **13,905,000 ns on 62,790 qubits** (VM); 10,283 ancilla qubits, admitted, every obligation holds |
| A layer of 12 Toffolis in parallel windows | not constructed | **1,310,247,000 ns on 1,213,180 qubits** (VM): 9 unthickened windows, each a data block and 12 port blocks; statements and systems admitted by the surgery certificate, every emitted row simulated (C2) |
| An 8-bit carry-lookahead adder (`qclaInPlaceStd(8, 3)`) | 215,479,454,000 ns on 45,152 qubits, serial | serial: **69,874,880,000 ns on 45,152 qubits** (VM). With windows: **18,507,461,000 ns on 718,214 qubits** (VM): 51 windows of 31 shapes, admitted by the certificate, the same operations as the serial stage |
| Whole program with windows | not constructed | lowered on the canonical labels (1,829 windows of 400 shapes, residual labels idle by a check), and every gadget with a window does its serial stage's logical operations (121 of 121); **no certificate and no listing** |

## Does the parallel surgery fit the chain

| Stage | A Toffoli layer | An 8-bit adder | The whole program |
|---|---|---|---|
| Logical stage (`.qppm`) | a cut of the installed stage | a cut | the installed stage, the baseline's by `rfl` |
| Lowering to windows (`.qec`), residual labels checked idle | passes | passes | passes: 1,829 windows, 8 min |
| Surgery certificate: every window measures exactly its products | passes | passes | **no result**: stopped at 17 GB |
| The windowed stage against the serial stage: the same logical operations | passes | passes | passes: 121 of 121 gadgets with windows |
| Staged compiler: the windows as physical rows, each simulated (C2), scheduled | passes; the trip check lists the pairs it does not prove apart ([1,476,878](Resource/Surgery/README.md#the-toffoli-layer)), which are the VM's to judge | passes, 422 s; the checks of the finished listing not run (memory) | not reached |
| Resource VM | `RESOURCE_VALIDATED` | `RESOURCE_VALIDATED` | not reached |

Nothing is refused in the installed stages. The comparison with the serial stage (`window_trace`) is the check
that follows a record from the merge that writes it to the frame that reads it; the certificate, the compiler and
the VM do not, and it is what refused an earlier windowed adder whose frames read record bands that had moved into
windows ([the receipts](Resource/Surgery/README.md)). Where the chain stops it stops for the memory of a 24 GB
machine: an LP24 window carries a whole 5,278-qubit block for each logical qubit of a magic state, so its merged
code and its round units are large.

## What is established

**The logical computation.** The logical stage is the baseline's byte for byte ([Semantic](Semantic/README.md)).
The code's checks are the baseline's as sets, and the canonical rows are a symplectic change of basis of the
baseline's declared rows ([`Resource/Code/relation.json`](Resource/Code/relation.json)). For every window the
admission certificate establishes on the ideal circuit that it measures exactly its listed products, residual rows
included, preserves the rest of the logical space and has complete frame corrections. Measuring the residual rows
leaves the program unchanged because no wire sits on a residual label: the stage is lowered on the 1,456 canonical
labels of each block (`prepare_qec --wires-per-block 1456`), and the window pass checks every label the stage
names before it builds such a window.

**The fault-tolerant physical implementation.** Not established. The layer runs with unthickened windows. Single
windows and the layer thickened to 12 layers (the paper's condition `2 m >= d` for a monomial seed at the assumed
distance 24) have the theorem's hypotheses decided on each window's declared rows (`Lp_surgery.certify`); the
theorems are cited. No lower bound on LP24's distance is proved here or in the baseline, and nothing is
established about circuit-level faults, a decoder, a threshold, atom loss or the success of a run.

**The resources.** Every number marked VM is a `RESOURCE_VALIDATED` verdict of the resource VM on a listing the
staged compiler produced, on the baseline's machine (`CainXu2026/Resource/System/Full`): its latencies and
permissive capacities.

## Which gaps of the baseline audit close

| Gap of the [baseline](../CainXu2026/Resource/README.md) | Here |
|---|---|
| Logical representatives rely on unpublished work; ours have large supports | Closed for LP24: a published construction, checked on the exact seed, gives representatives ten times lighter than the declared `X` rows; the serial schedule is 2.5 times shorter for it |
| Joint high-rate surgery: no construction for LP24 | Constructed and certified for the canonical sector: a 12-Toffoli layer and an 8-bit adder pass the whole chain to a VM verdict; a column of 364 measurements is built at a thickening of 12. Not closed for the program: its windows are lowered and compared with the serial stage, not certified and not compiled |
| The residual sector (16 × 91 cyclic labels and 24 others) | Made explicit and handled. The canonical sector's complement is 24 pairs, 16 of them with a weight-182 operator that every column or row window measures. A parallel program uses 1,456 labels a block, on a layout the compiler checks; it still needs 40 blocks |
| Code, rate and distance premise | Unchanged: the same code, the distance still an upper bound |
| Operation zone | Measured for the windows built: a window on one column holds 10,283 ancilla qubits, twice the block |
| Code protection | The hypotheses of a cited phenomenological theorem, checked window by window, at an assumed distance |
| Whole-block outputs, factory accounting, effective parallelism, finite-machine feasibility | Unchanged |

## Layout

| Path | What it is |
|---|---|
| `CainXuFixedFixCode.prog/` | The source: one line, a `use` of `CainXu2026.prog` |
| `CainXuFixedFixCode.qppm/` | Its logical Pauli product measurements (joined md5 `fe4056ef881c3e63d5d2e3d7c235ca2d`, the baseline's) |
| `CainXuFixedFixCode.qec/` | Its serial lowering to LP24 blocks with the canonical basis (md5 `d87ceed35ee12e6d1649f63c37731b38`) |
| `CainXuFixedFixCode.sysprog/` | The timed listing of the serial lowering at the paper point (md5 `5d82bb653f7607aff6296cf902982a95`, 131 MB) |
| [`Resource/`](Resource/README.md) | Findings; [the code and its bases](Resource/Inputs/README.md); [surgery windows](Resource/Surgery/README.md); [the serial listing and its verdict](Resource/System/README.md); the reproduction script |
| [`Semantic/`](Semantic/README.md) | The Lean module that identifies the logical stage with the baseline's |

## Reproduce

From the repository root, after `lake build nexpr_canon` and the `dune build` lines at the head of the script:

```
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR code          # LP24's canonical basis from the seed
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR relation      # against the baseline's labels
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR stages        # .prog -> .qppm -> .qec
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR listing       # .qec -> .sysprog (about 7 min, 8 GB)
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR vm            # the VM on the installed listing, 18 pieces
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR windows       # a column window and a two-block window
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR layer         # the Toffoli layer, serial and windowed, to VM verdicts (about 10 min, 6 GB)
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR adder         # the 8-bit adder, the same way
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR full-windows  # the whole program lowered with windows (8 min)
dune build --root compiler @test/qec_admission/runtest-lp_canonical_tests @test/qppm_to_qec/runtest-lp_surgery_tests @test/qec_to_sys/runtest-lp_windows @test/qec_to_sys/runtest-family_range
lake build FormalRV.Targets.CainXuFixedFixCode
```
