# Gidney2025: the gaps against the paper, attributed (2026-10-09)

[Back to resource index](../README.md) · [Faithfulness ledger](FAITHFULNESS_LEDGER.md) ·
[Runtime attribution (history of runs)](RUNTIME_ATTRIBUTION.md)

Gidney, *How to factor 2048 bit RSA integers with less than a million noisy qubits* (arXiv 2505.15917;
source `Library/Gidney2025/source/main.tex`, cited as `l.N`). This report takes each headline figure of the
paper and splits the difference to our compiled program into terms. Each term carries a class, as in the
ledger:
- **F**: faithful; the difference is the paper's own accounting or our exact count of what it describes.
- **A**: ours; a choice or limit of our program, compiler, machine model or layout.
- **G**: a candidate gap in the paper; it omits a cost that a faithful implementation pays.

**What is measured.** Our figures are the current point
([`Counterfactual_q1500k_parity`](../Inputs/Counterfactual_q1500k_parity/README.md)): listing md5 `f807fada`,
validated by the installed VM `9dabe3ba` at 2,455,618,125,564,004 ns and 1,116,399 peak qubits on the paper
machine with 1,500,000 qubits. Runtime terms are the listing's own declared times, read by
[`Tools/GapStudy`](../Tools/GapStudy/): its tables reproduce one prime's span and the program's end to the
nanosecond. They are the times the VM admitted, not a lower bound on any schedule. No term below comes from
a counterfactual compile yet (section 6).

## 1. Summary

| Quantity | Paper | Ours | Factor | Where the difference goes |
|---|---|---|---:|---|
| Toffolis per shot | 709,068,218 (l.1191 per factoring, ÷ 9.2 shots) | 806,994,122 | 1.14 | **Attributed**, exactly ([ledger, 2026-10-08](FAITHFULNESS_LEDGER.md#findings-added-2026-10-08-toffoli-count-attributed-formalrv-cd)): our actual prime set +4.0% (F); measured fix-ups charged as taken instead of at one half +8.9% (F, a bound over all records); one extra register bit and the readout additions +0.9% (A). |
| Runtime per shot | 12.07 h (l.1215) | 682.12 h = 28.42 d | 56.5 | **Attributed by operation** (section 2): the paper's arithmetic −12%; prime set +4%; our operation counts +12%; the latency of each operation ×55. Inside one AND, the time is split into its waits and lattice-surgery steps. |
| Physical qubits | 897,864 (l.1174) | 1,116,399 (peak) | 1.24 | **Attributed by region** (section 3): 380 more hot blocks +474,620 (A); cold storage −118,094 (A, partly an under-count of ours); a smaller compute region −124,498 (A); patch accounting −13,493 (A). |
| Logical qubits | 1,409 at the loop-4 peak; 1,537 with idle hot patches (l.1167, l.1173) | 1,791 declared, all live for the whole run | 1.27 | **Attributed by register** (section 4): every register keeps its own range, arithmetic registers take 3 blocks per bit, and the phase gradient and power-product workspace stay allocated. |
| Logical failure per shot | 6.7% at 10⁻¹⁵ per logical-qubit round, d = 25 (l.1155–1160) | the located-noise term is 2.16 at that rate: vacuous | — | **A consequence of the runtime** (section 2.7): the error budget needs pI ≤ 4.6·10⁻¹⁷ on our schedule. |

Three of the paper's own figures do not follow from its formulas (section 5). None of them changes a
conclusion.

## 2. Runtime

### 2.1 The paper's model

The paper multiplies the iteration counts of `tbl:subroutine-tallies` (l.1075) by 2 ms per addition, 2 ms
per lookup and 1 ms per phaseup (l.1192–1215). With its symbolic prime count |P| = ⌈nm/(ℓw₁)⌉ = 20,806 the
table gives **10.59 h**, not the stated 12.07 h. We could not find the missing 1.48 h (section 5). At our
prime set, |P| = 21,640 (`Tools/GridSearch/prime_set.py`; the ledger's item F), the same model gives
**11.01 h**, 1.832 s per prime.

### 2.2 The waterfall, per shot

| Step | Hours | Change | Class |
|---|---:|---:|---|
| The paper's stated estimate | 12.07 | | |
| Its own table and durations, \|P\| = 20,806 | 10.59 | −1.48 | paper-internal, unreconciled |
| Our prime count, \|P\| = 21,640 | 11.01 | +0.42 | F |
| Our operation counts at the paper's durations | 12.36 | +1.35 | F and A (below) |
| Our operation durations, the 21,640 primes | 682.06 | +669.70 | A (sections 2.4–2.6) |
| Outside the prime loop: setup, the final loop-1 pass and vent clearing, the frequency measurement | 682.12 | +0.06 | |

**Operation counts.** Per iteration, loops 1–3 and 2⁻¹ match the paper. Loop 4 and unloop 3 differ:

| Iteration | Ours: lookups, additions, phaseups | Paper | Why |
|---|---|---|---|
| loop 4 | 2, 3, 2 | 2.5, 1.5, 1 | the measured fix-up (a second lookup and a comparison) is reserved as taken (F, a bound); one phaseup grid per measured lookup output instead of one merged phaseup (A) |
| unloop 3 | 2, 3, 2 | 1.5, 2.5, 1 | the same |

At the paper's durations this is 2.057 s per prime instead of 1.832 s.

### 2.3 One prime, by loop

One prime is 113.466 s in our listing against the paper model's 1.832 s at the same counts.

| Loop | Iterations per prime | Ours per iteration | Paper per iteration | Ours per prime | Paper per prime | Ratio |
|---|---:|---:|---:|---:|---:|---:|
| loop 1 | 214 | 286.1 ms | 4 ms | 61.222 s | 0.856 s | 72× |
| loop 2 | 11 | 146.8 ms | 4 ms | 1.615 s | 0.044 s | 37× |
| unloop 2 | 11 | 134.3 ms | 4 ms | 1.477 s | 0.044 s | 34× |
| loop 3, startup | 1 | 163.0 ms | 2 ms | 0.163 s | 0.002 s | 81× |
| loop 3, body | 35 | 255.7 ms | 6 ms | 8.950 s | 0.210 s | 43× |
| loop 3, band swaps | 1 | 106.9 ms | — | 0.107 s | — | |
| loop 4 | 5 | 443.5 ms | 9 ms | 2.217 s | 0.045 s | 49× |
| unloop 3, body | 70 | 537.0 ms | 9 ms | 37.588 s | 0.630 s | 60× |
| unloop 3, band swaps | 5 | 14.8 ms | — | 0.074 s | — | |
| unloop 3, cleanup | 1 | 53.3 ms | 1 ms | 0.053 s | 0.001 s | 53× |
| **one prime** | | | | **113.466 s** | **1.832 s** | **62×** |

Every loop is 34–81 times the model. The cause is the duration of each operation, not the schedule
around the operations: the steps leave 0.6% of their pitch idle.

### 2.4 One prime, by kind of work

| Kind | Per prime | Share | Class |
|---|---:|---:|---|
| lookups (power products, fan-out, release) | 50.905 s | 44.9% | A (2.5) |
| additions (in-place, modular, conditional, comparison) | 27.445 s | 24.2% | A (2.5) |
| measured fix-ups, reserved as taken | 15.809 s | 13.9% | F as a bound; at the paper's one half it would be 7.9 s |
| streaming the exponent from cold storage and back | 10.377 s | 9.1% | G-stream: the paper leaves it to its 100K-qubit slack and to future work (l.1176–1180) |
| phaseups (power products, parity grids, release) | 4.502 s | 4.0% | A (2.5) |
| X readouts after each addition | 2.774 s | 2.4% | A |
| copies (CX cascades, register swaps) | 1.021 s | 0.9% | A |
| idle remainder of the loop-2 and unloop-2 pitch | 0.632 s | 0.6% | A (scheduler: every trip clocked at the longest) |

### 2.5 Operation durations

| Operation | Paper | Ours | Ratio |
|---|---:|---:|---:|
| one CCZ (one AND) | 25 µs: one lattice-surgery step, at the rate of six factories (l.1192) | 1.08 ms in a power product, 1.17 ms in an adder cell | 43–47× |
| addition, 32 bits (loop 1) | ≤ 2 ms (32 CCZ × 25 µs, doubled for the uncompute, rounded up; l.1195–1201) | 67.7 ms: forward 31 × 1.17 ms, CX cascade 6.6 ms, measurement-based uncompute 24.8 ms | 34× |
| lookup, 6 address bits | ≤ 2 ms (63 surgery layers × 25 µs; l.1203–1207) | 160.3 ms: 6-bit power product 74.3, fan-out 64 × 0.54 = 34.7, release 51.2 | 80× |
| phaseup, 6 address bits | ≤ 1 ms (l.1209–1212) | 30.1 ms on average: an unloop-3 step spends 60.3 ms on its two phaseups, two 3-bit power products and their release (31.7 ms, shared) and two 8 × 8 grids (14.3 ms each) | 30× |

### 2.6 Inside one AND

The adder's carry cell (`gidneyInterior`, one per bit) is 1,170.8 µs in the listing. Its timeline, read
from the listing's start times:

| Interval | Duration | What runs | The paper instead |
|---|---:|---|---|
| 0 – 168.6 µs | 168.6 µs | the `|CCZ>` request (150 µs factory latency) and its ports | six factories run continuously, one state per 25 µs, so a pipelined adder never waits (l.1192) |
| 168.6 – 235.1 µs | 66.5 µs | consuming the state: two waves of merges | one surgery step |
| 236.0 – 856.5 µs | 620.5 µs | three conditional correction blocks in sequence, about 207 µs each, every one reserved as taken | Clifford corrections teleported into Pauli products and applied after the operation, "rather than in a reaction limited fashion" (l.1346–1349; caption of fig. `adder-step-mock-ups`, l.1413) |
| 874.9 – 1,170.7 µs | 295.8 µs | the carry's CNOTs as three more waves of merges, then frame updates | the adder identity's three Z-parity products (l.1329–1338): the carry is computed by the same surgery that consumes the state |

Every merge is 25 rounds of 1,175 ns plus its decode, so sequential merges start about 47 µs apart. The
paper's surgery step is 25 rounds of 1 µs.

The lookups and phaseups use the same AND. The paper lets those ANDs *wander*: it teleports them without
correction and folds the corrections into the classical control (l.1509–1518, l.1558–1559). Ours corrects
each AND in place.

**Classification.** Each row is a choice of our program and compiler (A). The paper's constructions are
specified as mock-ups, not as compiled programs. This report does not show that its 25 µs per CCZ is
achievable; settling that needs the constructions built and measured (section 6).

### 2.7 What the runtime does to the error budget

The paper picks d = 25 so that a 12-hour shot of about 1,600 logical qubits, 6.9·10¹³ logical-qubit rounds,
fails with probability 6.7% at 10⁻¹⁵ per logical-qubit round (l.1155–1160). The current point maintains
**V = 1,081,447,773,963,572 block-rounds** (`location.block_rounds` of the VM report; 1,074,054,515,090,906 of
them hot). With the ledger's located-noise term, `2·pI·V` = 2.16 at the paper's 10⁻¹⁵: the bound is
vacuous. Break-even, `2·pI·V ≤ 0.1`, needs pI ≤ 4.6·10⁻¹⁷, about 22 times below the paper's target, so a
larger code distance and more qubits. A yoked block-round counts once here although the block holds 194
logical qubits, so per logical qubit the cold term is larger. This is a consequence of the runtime gap, not
a separate gap in the paper.

## 3. Physical qubits

### 3.1 The paper's board and ours

| Region | Paper (l.1166–1174) | Ours (peak) |
|---|---:|---:|
| cold storage | 1,280 × 430 = 550,400 | 7 yoked blocks × 61,758 = 432,306 |
| hot storage | 131 × 1,352 = 177,112 | 511 blocks × 1,249 = 638,239 |
| compute: factories and workspace | 7 × 18 × 1,352 = 170,352 | 45,854 above the maintained baseline at the peak |
| **total** | **897,864** | **1,116,399** |

Ours: data 536,207 plus maintenance measure qubits 534,338 is the maintained baseline 1,070,545; the VM's
peak adds 45,854.

### 3.2 The waterfall

| Step | Qubits | Change | Class |
|---|---:|---:|---|
| The paper | 897,864 | | |
| **Cold.** Whole yoked instances: 7 × 194 = 1,358 slots for 1,280 qubits, at the paper's accounting (83,232 per instance) | 930,088 | +32,224 | A (granularity) |
| Cold patch accounting: 241 qubits per d = 11 patch (data and measure) instead of 2(d+1)² = 288 | 845,864 | −84,224 | A (accounting; the paper's figure includes spacing) |
| Cold outer-check workspace: 62 measure qubits per instance instead of an extra row and column of 33 workspace patches (9,504) | 779,770 | −66,094 | **A, an under-count of ours** (3.3) |
| **Hot.** Patch accounting: 1,249 (625 data + 624 measure) instead of 1,352 | 766,277 | −13,493 | A (accounting) |
| 380 more hot blocks: 511 instead of 131 | 1,240,897 | +474,620 | A (section 4) |
| **Compute.** The VM's peak workspace instead of six factories and 54 workspace patches | 1,116,399 | −124,498 | A (on demand, at most two factories in use at once) |

At the paper's accounting, with six factories and its workspace, our layout would need 582,624 + 511 × 1,352
+ 170,352 = **1,443,848** qubits. Of the 545,984 above the paper, the register layout of section 4 is
513,760 (380 hot blocks at 1,352) and whole cold instances the other 32,224.

### 3.3 The cold code under-counts its outer checks

Our cold code `YokedSurface2D_d11_w16` [[30976,194,44]] (`Inputs/Counterfactual_q3M_cdb/yoked.qec`) uses
the paper's parameters (inner d = 11, 256 patches, outer [[256,194,4]]; `docs/design/YOKED_COLD_STORAGE_PROPOSAL.md`).
Its `outer` phase measures each of the 62 outer checks every 4,444 rounds with one ancilla qubit. Yoked
surface codes measure those checks by lattice surgery through "an extra row and column of workspace surface
code patches" (arXiv 2312.04522, l.355–371, as cited in the design document). The paper's 430 qubits per logical includes that workspace:
256 × 288 + 33 × 288 = 83,232 per instance, 429 per logical. At our accounting the workspace is about
33 × 241 = 7,953 qubits per instance, **about 55,700 for the seven**, which the current point does not
charge. The outer cycle's time is not on the critical path, so the runtime figure does not depend on it.

## 4. Logical qubits

The paper's peak (l.1167, `tbl:subroutine-qubit-tallies`) is loop 4: m + 3f + 2ℓ + len m live qubits, with
m = 1,280 in cold storage. Our program's register layout (`Gidney2025.prog` header) gives every register its
own range for the whole run:

| Register | Ours (blocks) | Paper's tally at the loop-4 peak |
|---|---:|---|
| exponent (cold) | 1,280 | m = 1,280 |
| phase gradient, 32 bits × 3 | 96 | not live: it serves only the final frequency measurement |
| discrete-log accumulator, (D + 2) × 3 | 102 | len m = 11 |
| output accumulator, (f + 2) × 3 | 105 | 3f = 99 (f and its two temporaries) |
| residue and helper, 2 × (ℓ + 2) × 3 | 138 | 2ℓ = 42 |
| address | 6 | — |
| power products | 64 | — (the paper's compute-region workspace) |
| **total** | **1,791** | **1,432** by the formula; 1,409 stated |

- **Stride 3 (A).** Each bit of an arithmetic register takes three blocks, for the in-place adder's carry
  and temporary.
- **No reuse across loops (A).** The paper's peak counts only the registers live in loop 4; ours keeps all
  of them, including the gradient (96) and a discrete-log register at full width (102 against 11).
- **Workspace (A).** The address and power-product registers are hot storage here; the paper places that
  work in its compute region.

## 5. Figures of the paper that do not follow from its formulas

| Figure | Stated | From the paper's own formula | Effect |
|---|---|---|---|
| runtime per shot | 12.07 h (l.1215) | 10.59 h from `tbl:subroutine-tallies` at 2/2/1 ms and \|P\| = 20,806 | the stated figure is 14% higher, so it is conservative. No natural variant of the model reproduces it: \|P\| from ℓ or ℓ − 1 bits per prime, loop counts W or W + 1, a phaseup at 1 or 2 ms, loop 2 over len m or ℓ |
| peak logical qubits | 1,409 (l.1167); 1,399 (`tbl:logical-costs`) | m + 3f + 2ℓ + len m = 1,280 + 99 + 42 + 11 = 1,432 | 23 more |
| hot logical qubits | 131 (l.1169) | 3f + 2ℓ + len m = 152 | 21 more hot patches: +28,392 qubits, 926,256 in all, still under a million |

## 6. Next measurements

Each estimate above can be turned into a measurement by a counterfactual run: change one input, recompile,
and have the VM validate it. On this machine each run is about 45 min of staged compile and 7 min of VM.

| Run | What it measures |
|---|---|
| machine with `magic_state_latency_ns` 25,000 | the share of the factory wait in each AND |
| surface round of 1,000 ns (the paper's cycle) | the effect of our 1,175 ns round |
| measured fix-ups at one half (a second listing with each fix-up scheduled half the time) | the paper's expectation instead of our bound |
| the yoked code with its outer workspace patches | the cold under-count of 3.3 |

Closing the AND latency itself needs the paper's constructions in the program and compiler: wandering ANDs
with classically tracked corrections, deferred Clifford corrections, and the Z-port adder block. That is a
design decision for the project owner.

## Reproduce

From the repository root, with the point's listing joined (`python scripts/program_sources.py join
FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k_parity/Gidney2025.sysprog g25.sysprog`)
and `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb`:

    python -X utf8 FormalRV/Audit/Gidney2025/Resource/Tools/GapStudy/gap_tables.py g25.sysprog $C/execution.cold.inputs
    python FormalRV/Audit/Gidney2025/Resource/Tools/GapStudy/calltree.py g25.sysprog $C/execution.cold.inputs gidneyAddNoCarry__Hot2 --depth 1

The first prints the tables of 2.3–2.5. The second opens any gadget at the arguments of its first call
(`--bind` sets a loop variable; `--min-ns` hides small items). The AND timeline of 2.6 is the start times in
`gidneyInterior__Hot2.sysprog` of the listing's stage folder.
