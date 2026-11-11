# CainXuFixedFixCode: the Cain–Xu program on LP24 with its canonical logical basis

**The Cain–Xu audit runs on LP24 `[[5278, 1480, <= 24]]` with logical representatives of up to 1,672 sites and
no parallel surgery. This study keeps the code, the machine and the program, and changes the code's logical
basis to the canonical basis of Zheng, Zheng, Jiang and Xu
([arXiv:2607.28605v2](https://arxiv.org/abs/2607.28605)), whose criterion the exact LP24 seed satisfies. The
canonical representatives have 120 to 126 sites, and they are the operators that paper's thickened hypergraph
surgery measures in parallel.** The whole program is compiled serially on the new basis. With parallel windows,
a Toffoli layer of the program's adder and an 8-bit adder pass every stage of the chain, from the logical
stage to a VM-validated listing; the whole program is lowered on a layout that leaves the code's 24 residual
logical qubits idle, which the compiler checks, does the logical operations of its serial stage, and stops at
the surgery certificate for the size of its windows. The whole program with windows compiled to a listing and
through the VM is the [smaller code's](../CainXuFixedSmallerCode/README.md) result.

[Resource findings](Resource/README.md) · [The code, its basis and the baseline's labels](Resource/Inputs/README.md) ·
[Surgery windows](Resource/Surgery/README.md) · [The serial listing](Resource/System/README.md) ·
[Semantic scope](Semantic/README.md) · [The baseline audit](../CainXu2026/README.md) ·
[The construction](../../../docs/design/CANONICAL_LP_SURGERY.md) ·
[The same study on a smaller code](../CainXuFixedSmallerCode/README.md)

## The result

| | CainXu2026 (baseline) | CainXuFixedFixCode |
|---|---|---|
| Logical program | `CainXu2026.prog`, `CainXu2026.qppm` | the same: a `use` of `CainXu2026.prog`; the parsed source and the logical stage are the baseline's (Lean, by `rfl`) |
| Code | LP24, its declared basis: `Z` rows of 128 to 890 sites (mean 398), `X` rows of 182 to 1,672 (mean 1,274) | LP24, the same checks; canonical basis: 1,456 pairs of 120 to 126 sites, 24 residual pairs |
| The canonical-basis criterion on the exact seed | not examined | holds: `rank B(A) = 271`; 31 of 35 pivot choices are admissible; the pivot block is not invertible, which leaves the residual sector |
| Whole program, serial lowering: runtime bound | 80,178,156,211,480,799,000 ns, 2,541 years (VM, 18 pieces) | **31,994,620,134,287,322,000 ns, 1,013.9 years** (VM, 18 pieces, every one validated) |
| Whole program, serial lowering: peak qubits | 400,371 | 403,776 |
| A layer of 12 Toffolis, serial | 41,971,236,000 ns on 45,152 qubits | 14,206,020,000 ns on 45,152 qubits |
| A whole column in one window: 364 `Z` measurements | not constructed | **13,905,000 ns on 62,790 qubits** (VM); 10,283 ancilla qubits, admitted, every obligation holds |
| A layer of 12 Toffolis in parallel windows | not constructed | **1,310,247,000 ns on 1,213,180 qubits** (VM): 9 unthickened windows, each a data block and 12 port blocks; statements and systems admitted by the surgery certificate, every emitted row simulated (C2) |
| An 8-bit carry-lookahead adder (`qclaInPlaceStd(8, 3)`) | 215,479,454,000 ns on 45,152 qubits, serial | serial: **69,874,880,000 ns on 45,152 qubits** (VM). With windows: **18,507,461,000 ns on 718,214 qubits** (VM): 51 windows of 31 shapes, statements and systems admitted by the certificate, the same operations as the serial stage |
| Whole program with windows | not constructed | lowered on the canonical labels (1,829 windows of 400 shapes, residual labels idle by a check), and **every gadget with a window does its serial stage's logical operations** (121 of 121); **no certificate and no listing**: the certificate of windows of up to 1,457 blocks passed 17 GB and was stopped |

## Does the parallel surgery fit the chain

The question of this study since 2026-11-10 (owner): whether the parallel surgery is correct and whether it
passes through every stage of the chain; fault tolerance is not asked.

| Stage | A Toffoli layer | An 8-bit adder | The whole program |
|---|---|---|---|
| Logical stage (`.qppm`) | a cut of the installed stage | a cut | the installed stage, the baseline's by `rfl` |
| Lowering to windows (`.qec`), residual labels checked idle | passes | passes | passes: 1,829 windows, 8 min |
| Surgery certificate: every window measures exactly its products | passes | passes | **no result**: stopped at 17 GB |
| The windowed stage against the serial stage: the same logical operations | passes | passes | passes: 121 of 121 gadgets with windows |
| Staged compiler: the windows as physical rows, each simulated (C2), scheduled | passes: no check refuses; the trip check lists the pairs it does not prove apart ([1,476,878](Resource/Surgery/README.md#the-toffoli-layer)), which are the VM's to judge | passes: 422 s; the checks of the finished listing not run (memory) | not reached |
| Resource VM | `RESOURCE_VALIDATED` | `RESOURCE_VALIDATED` | not reached |

Nothing is refused in the stages installed now. The adder's first windowed stage was a wrong program that the
certificate had admitted: the frames of the carry tree's P and C levels kept reading the record bands of merges
that had moved into windows. The comparison with the serial stage refuses that; the window pass was fixed on
2026-11-10 and every windowed receipt regenerated
([the receipts](Resource/Surgery/README.md)). Where the chain stops it stops for the memory of a 24 GB machine:
an LP24 window carries a whole 5,278-qubit block for each logical qubit of a magic state, so its merged code
and its round units are large.

## What is established, at three levels

**The logical computation.** The logical stage is the baseline's byte for byte
([Semantic scope](Semantic/README.md)). The code's checks are the baseline's, as sets; the canonical rows are a
symplectic change of basis of the baseline's declared rows ([`Resource/Code/relation.json`](Resource/Code/relation.json)).
For every window the admission certificate establishes on the ideal circuit that it measures exactly its listed
products, residual rows included, preserves the rest of the logical space and has complete frame corrections.
Measuring the residual rows leaves the program unchanged because no wire sits on a residual label: the stage
is lowered on the 1,456 canonical labels of each block (`prepare_qec --wires-per-block 1456`) and the window
pass checks every label the stage names before it builds such a window.

**The fault-tolerant physical implementation.** Not this study's question since 2026-11-10 (owner: the
correctness of the parallel surgery and its fit in the chain). The layer runs with unthickened windows. What was
built before stays: single windows and the layer thickened to 12 layers, the paper's condition `2 m >= d` for a
monomial seed at the assumed distance 24, with the theorem's hypotheses decided on each window's declared rows
(`Lp_surgery.certify`) and the theorems cited. 24 is an upper bound on LP24's distance: no lower bound is proved
here or in the baseline, and nothing is established about circuit-level faults, a decoder, a threshold, atom
loss or the success of a run.

**The resources.** Every number marked VM is a `RESOURCE_VALIDATED` verdict of the resource VM on a listing the
staged compiler produced, on the baseline's machine: its latencies, permissive capacities.

## Which gaps of the baseline audit close

| Gap of the [baseline](../CainXu2026/Resource/README.md) | Here |
|---|---|
| Logical representatives rely on unpublished work; ours have large supports | Closed for LP24: a published construction, checked on the exact seed, gives representatives ten times lighter than the declared `X` rows; the serial schedule is 2.5 times shorter for it |
| Joint high-rate surgery: no construction for LP24 | Constructed and certified for the canonical sector. A 12-Toffoli layer and an 8-bit adder pass the whole chain to a VM verdict; a column of 364 measurements is built at a thickening of 12. Not closed for the program: its windows are lowered and compared with the serial stage, not certified and not compiled |
| The residual sector (16 × 91 cyclic labels and 24 others) | Made explicit and handled. The baseline's cyclic labels are not the canonical labels; the canonical sector's complement is 24 pairs, 16 of them with a weight-182 operator that every column or row window measures. A parallel program uses 1,456 labels a block, on a layout the compiler checks; it still needs 40 blocks |
| Code, rate and distance premise | Unchanged: the same code, the distance still an upper bound |
| Operation zone | Measured for the windows built: a window on one column holds 10,283 ancilla qubits, twice the block |
| Code protection | The hypotheses of a cited phenomenological theorem, checked window by window, at an assumed distance |
| Whole-block outputs, factory accounting, effective parallelism, finite-machine feasibility | Unchanged |

## Reproduce

From the repository root, after `lake build nexpr_canon` and the `dune build` lines at the head of the script:

```bash
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR code       # LP24's canonical basis from the seed
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR relation   # against the baseline's labels
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR stages     # .prog -> .qppm -> .qec
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR listing    # .qec -> .sysprog (about 7 min, 8 GB)
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR vm         # the VM on the installed listing, 18 pieces
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR windows    # a column window and a two-block window
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR layer      # the Toffoli layer, serial and windowed, to VM verdicts (about 10 min, 6 GB)
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR adder      # the 8-bit adder, the same way
FormalRV/Audit/CainXuFixedFixCode/Resource/Tools/reproduce.sh OUT_DIR full-windows  # the whole program lowered with windows (8 min)
dune build --root compiler @test/runtest-lp_canonical @test/runtest-lp_surgery @test/runtest-lp_windows @test/runtest-family_range
lake build FormalRV.Targets.CainXuFixedFixCode
```

## What is in this folder

| Path | What it is |
|---|---|
| `CainXuFixedFixCode.prog/` | the source: one line, a `use` of `CainXu2026.prog` |
| `CainXuFixedFixCode.qppm/` | its compilation to logical Pauli product measurements (md5 `fe4056ef881c3e63d5d2e3d7c235ca2d`, the baseline's) |
| `CainXuFixedFixCode.qec/` | its serial lowering to LP24 blocks with the canonical basis (md5 `d87ceed35ee12e6d1649f63c37731b38`) |
| `CainXuFixedFixCode.sysprog/` | the timed listing of the serial lowering at the paper point (md5 `5d82bb653f7607aff6296cf902982a95`, 131 MB) |
| [`Resource/`](Resource/README.md) | findings, the code's declaration and reports, the windows' evidence, the listing's verdict, the reproduction script |
| [`Semantic/`](Semantic/README.md) | the Lean module that identifies the logical stage with the baseline's |
