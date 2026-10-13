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

**Installed 2026-10-09.** The removals of section 6 (transversal readouts, AutoCCZ corrections, the peeled
first trip) are installed: the current point is [`Counterfactual_q1500k_accx`](../Inputs/Counterfactual_q1500k_accx/README.md), **19.21 d**, 1,114,390 peak
qubits. The decomposition below is of the 28.42 d listing that the removals started from.

**Current point, 2026-10-10: data rounds without routes.** The phase gradient lives on the discrete-log
register's blocks (Lean repaired, `bdd1c8cc`).
- **Without the yoked outer-check workspace**, the program fits the paper's own machine:
  [`PaperMachine_q1M`](../Inputs/PaperMachine_q1M/README.md), 18.86 d and 994,486 peak qubits (section 3.4).
- **With the workspace charged** (section 3.3):
  [`Counterfactual_q1051k_ws`](../Inputs/Counterfactual_q1051k_ws/README.md), 19.05 d and 1,050,388 peak
  qubits. That is 5.0% over the paper's one million, and the excess is our hot-register layout.
- **With streamed decodes** (owner decision; section 6):
  [`Counterfactual_q1051k_stream`](../Inputs/Counterfactual_q1051k_stream/README.md), the same program and
  machine, with the decoder latency `10000 + 1000*n/624 ns` per job of 10 rounds. 16.11 d and 1,050,388
  peak qubits.
- **With the hot data blocks' rounds proved local** (owner decision; section 6), the point is
  [`Counterfactual_q1055k_local`](../Inputs/Counterfactual_q1055k_local/README.md): those rounds request no
  route, which costs 3,826 qubits at the peak. **15.39 d and 1,054,214 peak qubits** on 1,055,000 qubits,
  5.4% over the paper's one million.
- **The program was repaired on 2026-10-11** (soundness finding S2, `47f17067`: a modular accumulator, one
  window table, 21,696 primes where the instance had 21,640). That point is re-recorded on it:
  the same recipe gave 15.35 d before the repair, and the 0.04 d are the 56 more primes. Every other
  figure of this report, the decomposition below included, is of the program before the repair.
- **With the logical-ancilla blocks' rounds proved local too** (2026-10-11, owner decision; sections 2.11
  and 6), the point is [`Counterfactual_q1056k_ancilla_local`](../Inputs/Counterfactual_q1056k_ancilla_local/README.md): no round of the surface code requests a
  route, which costs 1,311 more qubits at the peak. **14.69 d and 1,055,525 peak qubits** on 1,056,000
  qubits, 5.6% over the paper's one million.
- **With releases not moved late** (2026-10-12, owner decision), the point is
  [`Counterfactual_q1048k_prompt_releases`](../Inputs/Counterfactual_q1048k_prompt_releases/README.md): the staged option `prompt-releases` leaves a factory's workspace
  release where the scheduler first put it, which takes 7,786 qubits off the peak. **14.68 d and 1,047,739
  peak qubits** on 1,048,000 qubits, 4.8% over the paper's one million. One prime is 58,470,463,800 ns.
- **With dead blocks read out** (2026-10-12, owner decision), the point is
  [`Counterfactual_q1048k_reset_read`](../Inputs/Counterfactual_q1048k_reset_read/README.md): the lowering options `gadget-read` and `reset-read` replace the
  surgeries that measured a block released right after (the ancilla block of every fused CNOT and fan-out;
  the `H` and measurement of every measured uncomputation) by transversal readouts. **10.60 d and 1,047,739
  peak qubits** on the same 1,048,000 qubits. One prime is 42,212,978,158 ns, 23 times the paper model's
  1.832 s (32 times before): lookups 17.69 s, additions 9.92 s, streaming between cold and hot storage
  5.99 s, measured fix-ups reserved as taken 5.65 s, phaseups 2.08 s. `reset-read` has no Lean pass yet.
  Measured on the way, compile only: `gadget-read` alone gives a prime of 52,714,126,733 ns; both options
  on 1,088,000 qubits, where the adder's forward cells overlap by the wait for the magic state (the VM
  charges two overlapping trips twice a trip's peak, and one `|AutoCCZ>` request holds 29,961 qubits of the
  41,000 this machine has beyond its data), 40,082,623,168 ns; the current recipe on 1,088,000 qubits
  without the two options, 56,433,936,510 ns (−3.5% against 58,470,463,800).
- **With record areas proved apart and the yoked round's heavy checks under one route** (2026-10-12, owner
  decision), the point is [`Counterfactual_q1048k_heavy_route`](../Inputs/Counterfactual_q1048k_heavy_route/README.md): the staged options `frame-order`
  and `heavy-route` on the same `.qec` and machine. **8.46 d and 1,047,739 peak qubits** on 1,048,000
  qubits. One prime is 33,680,292,233 ns, 18 times the paper model's 1.832 s (23 times before): lookups
  13.26 s, additions 9.92 s, measured fix-ups reserved as taken 4.65 s, streaming between cold and hot
  storage 3.11 s (5.99 s before), phaseups 1.83 s. With `frame-order` alone a prime is 36,567,237,833 ns
  (compile only). Of a transfer's 1.21 ms, 0.52 ms are 44 rounds of the whole yoked block at
  11.8 µs and 0.57 ms the last decode window of its 35,399 syndrome bits a round through one 624 bits/µs
  decoder.
- **With the cold merges on the inner check phase** (2026-10-12, owner decision), the point is
  [`Counterfactual_q1048k_merge_phase`](../Inputs/Counterfactual_q1048k_merge_phase/README.md): the lowering option `merge-phase`, with which a merge with a yoked
  block extracts the block's every-round phase only, as the paper has the streaming "interleaved with the
  required yoke checks". **8.19 d and 1,047,739 peak qubits** on 1,048,000 qubits. One prime is
  32,619,908,537 ns, 18 times the paper model's 1.832 s: lookups 13.26 s, additions 9.92 s, measured
  fix-ups reserved as taken 4.65 s, streaming between cold and hot storage 2.04 s (3.11 s before), phaseups
  1.83 s. Of a transfer's 0.79 ms, 0.11 ms are its 44 rounds and 0.57 ms the last decode window.
- **With a yoked block decoded patch by patch** (2026-10-12, owner decision), the point is
  [`Counterfactual_q1048k_cell_decode`](../Inputs/Counterfactual_q1048k_cell_decode/README.md): the staged option `cell-decode`, with which the decode of a merge is
  one job per patch of the block (the patches derived from the code's declared checks), each stating the
  window of its own block's rounds. **7.83 d and 1,047,739 peak qubits** on 1,048,000 qubits. One prime
  is 31,192,693,745 ns, 17 times the paper model's 1.832 s: lookups 13.26 s, additions 9.92 s, measured
  fix-ups reserved as taken 4.65 s, phaseups 1.83 s, streaming between cold and hot storage 0.62 s (2.04 s
  before). Of a transfer's 0.24 ms, 0.11 ms are its 44 rounds and 0.02 ms the last decode window.
- **With the adder's cells overlapping** (2026-10-12, owner decisions), the point is
  [`Counterfactual_q1050k_memory_tails`](../Inputs/Counterfactual_q1050k_memory_tails/README.md): the staged options `memory-tails` and `late-prep`, on 1,050,000
  qubits, judged in the VM's mode `--memory-tails` (a loop trip in flight is charged what it still holds).
  **7.29 d and 1,046,643 peak qubits.** One prime is 29,028,089,395 ns, 16 times the paper model's 1.832 s:
  lookups 13.24 s, additions 8.18 s (9.92 s before), measured fix-ups reserved as taken 4.40 s, phaseups
  1.83 s, streaming between cold and hot storage 0.62 s. An adder cell starts every 288,510 ns (438,760 ns
  before): what is left of it is its own surgery, 46 µs to consume the state, 10 µs of reaction and three
  CNOTs. A lookup's AND still waits 150 µs for a state of its own in a period of 215 µs.
- **With the lookups' ANDs and release corrections overlapping and a factory's tiles counted once**
  (2026-10-13), the current point is [`Counterfactual_q1054k_guard_windows`](../Inputs/Counterfactual_q1054k_guard_windows/README.md): the staged options `wide-loops`
  and `guard-windows` and the factory contracts' workspace without the output's tiles, on 1,054,000 qubits,
  judged in the VM's mode `--memory-tails`. **6.19 d and 1,053,667 peak qubits.** One prime is
  24,633,946,545 ns, 13 times the paper model's 1.832 s: lookups 9.93 s (13.24 s before), additions 8.18 s,
  measured fix-ups reserved as taken 3.66 s, phaseups 1.49 s, streaming between cold and hot storage 0.62 s.
  A lookup's AND starts every 107,725 ns (215,450 ns before), two factories at a time; a third at a time
  would need about 23,400 more qubits (a factory's nine tiles of workspace and its nine output blocks). A
  correction of a lookup's release starts every 65,200 ns (138,214 ns before), the time it holds the address
  qubit of its level.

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
| Runtime per shot | 12.07 h (l.1215) | 682.12 h = 28.42 d | 56.5 | **Attributed by operation** (section 2): the paper's arithmetic −12%; prime set +4%; our operation counts +12%; the latency of each operation ×55. Inside one AND, the time is split into its waits and lattice-surgery steps. **At the current point (19.05 d)**, our decoder model, which charges a decode's whole input after its last round where the paper assumes a 10 µs reaction time, is 3.92 d (2.9, 6); merged surgery rounds change the runtime by under 0.6 d either way (2.9). **Streamed decodes** with a latency growing with the job (installed 2026-10-10): 16.11 d (6). **Data rounds without routes** (installed 2026-10-10): 15.35 d, at 3,826 more qubits (6); 15.39 d on the program repaired on 2026-10-11 (56 more primes). |
| Physical qubits | 897,864 (l.1174) | 1,116,399 (peak) | 1.24 | **Attributed by region** (section 3): 380 more hot blocks +474,620 (A); cold storage −118,094 (A, partly an under-count of ours); a smaller compute region −124,498 (A); patch accounting −13,493 (A). **On the paper's 1,000,000-qubit machine** (installed 2026-10-10): with the phase gradient on the discrete-log blocks, 994,486 qubits and 18.86 d (3.4). **With the yoked outer-check workspace charged** (3.3): 1,050,388 qubits and 19.05 d, 5.0% over one million, the excess our hot registers. |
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
| lookups (power products, fan-out, release) | 50.905 s | 44.9% | A (2.5, 2.6, 2.8) |
| additions (in-place, modular, conditional, comparison) | 27.445 s | 24.2% | A (2.5) |
| measured fix-ups, reserved as taken | 15.809 s | 13.9% | F as a bound; at the paper's one half it would be 7.9 s |
| streaming the exponent from cold storage and back | 10.377 s | 9.1% | open: our model is conservative (it merges and decodes the whole yoked block, 2.8); the paper gives no model and names this as its worry (G-stream, l.1176–1180) |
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

**Every merge step is about 47 µs; the paper's is 25 µs.** Our listing does not model a merge as one merged
patch. It first measures the logical product 25 times in sequence, each time through a 13-qubit cat state
(`for rv_s < 25 every 700 ns`, 17.5 µs), and only then runs the patches' 25 rounds of 1,175 ns (29.4 µs). In
lattice surgery the seam checks are measured inside the merged patch's own d rounds of 1 µs (l.1192). So
the AND is about 25 sequential surgery steps at 1.9 times the paper's step: ours (A), both the number of
steps and the time per step.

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

### 2.8 Two more costs of ours: the fan-out rounds and the cold accesses

**A lookup's fan-out entry (0.54 ms; 34.7 ms of a 6-bit lookup).** Each entry is a multi-target CX through
a cat state. Our listing stretches every round of its merge by 131 ns per target: the round is
`131·(W − 1) + 1175` ns, 3.9 µs for W = 22 targets. A merged patch measures its stabilizers in parallel,
so its round does not grow with the weight of the product it measures. The paper relies on exactly this
("the marginal cost of targeting a larger Pauli product is notably lower than the marginal cost of doing
another gate", l.1483). **A**, the staged compiler's model of a fan-out merge.

**Streaming one exponent qubit (4.03 ms; 10.4 s per prime, 9.1%).** A Z-split copy from the yoked block to
a hot patch. Its two large parts are:
- **1.69 ms: 44 merge rounds at 38.4 µs.** Each round runs the whole yoked block's round helper: all 30,782
  checks of its 30,976 qubits, the 62 outer checks among them on one ancilla each, which stretches the
  round to 37.2 µs.
- **About 2.2 ms decoding** that whole volume, 44 × 30,782 syndrome bits, through one 624 bits/µs decoder.

A faithful merge would run rounds only on the inner patches the logical's support touches, about 1.2 µs
each, and leave the yoke checks to their own outer cycle; streaming one qubit would then take about
0.2 ms. The staged compiler deliberately makes a merge's extraction measure every check of its parent
blocks, so this is a choice of our model. How lattice surgery should run on a yoked logical is settled
neither by our model nor by the paper, which names the yoke measurements during streaming as its worry and
leaves the schedule to future work (G-stream, l.1176–1180). **Open; ours is conservative.**

### 2.9 Merged surgery rounds and the decoder model (measured 2026-10-10)

Section 2.6 found that our merge step measures the logical product 25 times through a cat state and only then
runs the blocks' 25 rounds; lattice surgery measures the seam inside the merged patch's own rounds. We built
that construction and measured it. **It is not installed.**

**What was built** (in the compiler since `bd1f014c`, both options off by default; every staged checker passing):
- `prepare_qec --opt merge-windows`: a product group at the top of a unit body is measured by one surgery
  window, the merged code's rounds (formalrv-17's generator: a part, or a bridged system over several
  blocks), certified by `Qec_surgery_certificate`. In this program: 70 windows of 7 shapes (the adder cells'
  state-consuming products, the Y-state synthesis items, the QFT stage); the 136 merges inside loops and
  guards stay serial.
- `qec_sys_staged --opt layered-windows`: a window round runs as one layered round, as our round helpers do:
  1,175 ns instead of 8,925 ns in row order. C2 reads every row's circuit from the emitted round and refuses
  an interleaving whose non-commuting gates cross. P6 reads a window's outcome parity by its band, not as the
  whole syndrome register (which ran an adder cell's three windows one after another). With `parallel-decode`
  a window decodes one job per slot, as a serial merge decodes block by block.

**Result.** The same `.qppm` and `.qec` recipe with `merge-windows`, the current point's machine and staged
recipe; the VM (installed `9dabe3ba`) with the listing's header raised to 1,100,000 qubits, so runtimes are
compared:

| Listing | VM verdict | Runtime | Peak qubits |
|---|---|---:|---:|
| current point, serial merges (`Counterfactual_q1051k_ws`) | RESOURCE_VALIDATED | 19.05 d | 1,050,388 |
| windows, rounds in row order | RESOURCE_VALIDATED | 35.68 d | 1,056,067 |
| windows, layered rounds, outcome read by its band | RESOURCE_VALIDATED | 20.24 d | 1,057,940 |
| windows, also decoded per slot | RESOURCE_VALIDATED | 19.64 d | 1,057,940 |

**Why windows lose on our machine model.** A window's merged rounds are shorter than a serial merge:
25 × 1,550 ns = 38.75 µs, against 17.5 µs of cat-state products plus 29.4 µs of block rounds. But a window's
outcome is a parity of the merged code's last round, so it waits for the decode of the merged syndrome. Our
decoder model starts a decode after its last round and charges the whole input, at 624 bits/µs per decoder,
before the 10 µs latency: 26.0 µs per slot. The serial merge reads its outcome from its 50 cat-state records
alone (10 µs), and decodes the blocks' syndromes off the critical path. To the outcome: window ≈ 75 µs, serial
≈ 57 µs. An adder cell takes 561 µs with windows, 523 µs serial.

**The paper's assumption.** The paper assumes "a control system reaction time of 10 microseconds" (l.91,
l.1223): a decoder that keeps pace with the syndrome stream and answers 10 µs after the last round.
Counterfactual: `decoder_bandwidth` 624 → 15,600 bits/µs (×25, so a 25-round decode's input costs one round,
as if streamed), everything else unchanged:

| Listing, streaming decoder | Runtime | Against the same listing at 624 bits/µs |
|---|---:|---:|
| serial merges (the current point) | 15.13 d | −3.92 d (−20.6%) |
| windows (layered, decoded per slot) | 15.05 d | −4.59 d (−23.4%) |

With the paper's decoder the windows are 0.08 d (0.5%) faster than the serial merges on the same decoder;
on ours they are 0.59 d slower. **Merged rounds, as we build them, are not where the runtime gap is; our
decoder model is (3.92 d, section 6).** The current point does not use the windows.

**A second finding: the serial merge decides its outcome before its data syndrome is decoded.** In the current
listing an adder cell's merge outcomes are decoded by about 197 µs and steer the readouts that follow, while the
blocks' syndromes are decoded at about 488 µs. A data error during the cat-state products flips every later
product outcome; telling it from measurement errors needs the data syndrome. A decoder that corrects the
outcome with the data syndrome puts the blocks' decode (25 µs input and 10 µs latency, blocks in parallel) on
the serial merge's critical path too, about 35 µs per merge step. Our serial timing is in this sense optimistic
under our own decoder model (A). The VM checks the listing's times and services, not what a decode can
infer, so no verdict changes; the critical path would.

**Qubits.** A window holds every check qubit of its merged rounds at once (1,298 for two slots), and the
adder cell's three windows run together: the peak rises by 7,552 to 1,057,940, above the current point's
1,051,000-qubit machine.

**Left open.** The two slots of a window round serialize on their shared bridge qubit (1,550 ns instead of
1,175 ns per round, 9.4 µs per window); one round unit per window would remove it. C6 leaves 173 overlapping
loops to the VM (92 serial): consecutive rounds' slot calls overlap by 800 ns on the bridge qubit, whose gates
commute.

### 2.10 The current point's prime (measured 2026-10-10)

Sections 2.3–2.6 decompose the 28.42 d listing. The current point (19.05 d) spends **76.0 s per prime**
against the paper model's 1.832 s (42×; `Tools/GapStudy/gap_tables.py` on the listing):

| Kind | Per prime | Share |
|---|---:|---:|
| lookups | 32.87 s | 43.2% |
| streaming the exponent between cold and hot storage | 11.10 s | 14.6% |
| measured fix-ups, reserved as taken | 9.82 s | 12.9% |
| additions (in-place adder 8.72 s, the others 7.89 s) | 16.61 s | 21.8% |
| phaseups | 3.64 s | 4.8% |
| X readouts, copies, pitch remainder | 2.01 s | 2.6% |

A 6-bit lookup (`lookupPP`) is 104.4 ms (the paper: at most 2 ms):
- **its release, 47.4 ms**: each of the power product's ANDs is uncomputed and corrected in place, a step of
  667 µs: seven blocks of 25 rounds in sequence and a fix-up of four more, reserved as taken. The paper's ANDs *wander*:
  their corrections fold into the classical control (l.1509–1518). **A**: a `.prog` construction we have not
  built;
- **its 64 fan-out entries, 34.4 ms** (537 µs each): 25 cat rounds of the 23-member fan at 5,060 ns, 25 rounds
  of the fan's merged extraction over 23 blocks at 3,926 ns, and six 25-round blocks;
- **its power product, 22.7 ms.**

**Routing.** The fan's extraction round is `every 131*(W - 1) + 1175 ns`, 3,926 ns at W = 22: its 22 members'
rounds start 131 ns apart (section 2.8 found the same). Each surface round reserves its route's bandwidth,
1,249 qubits per 100 ns route latency (12,490 qubits/µs), for the round's span, and the machine's 121,680
qubits/µs admits nine at once: 1,175 ns / 9 ≈ 131 ns. Every VM verdict of this program has the routing service
at its limit. A surface patch's own round is nearest-neighbour and needs no route (the `local-rounds`
exemption), but in this program L2b does not prove that the round helpers' calls each name one block, so both
surface helpers keep their routes (`keep-routes`) and no call uses the exemption (`L2 round blocks: 0 calls`).
A compile without `keep-routes` names the two calls it does not prove:
- `surfaceRound__Surface` in `mxDescending`, block `244783 + 625·(rv_database + base + 3q − 1280)`: its upper
  bound needs `rv_database = 0` (every call passes the program's 0, but no fact says so), the gadget's
  quantified `requires` `∀ k < W . base + 3k < dim` at k = q, and `dim ≤ 1695`;
- `surfaceRoundLogicalAncilla__Surface` in `powerProductRelease`: a call in the same trip is not proved apart
  from the held block (the logical-ancilla clause (b)).

**A**: a gap in our prover, not in the machine.

### 2.11 Inside one AND at the current point (measured 2026-10-11)

Read from the current point's listing (`e6f8a2ca`; `38bf0667` since the fix of soundness finding S11, with
the same times) and its VM verdict; nothing here is a new compile except the trial listings named below.
The point has since been re-recorded for soundness finding S15 (`4d780dc3`: every guard after its selector's
read). That moves a prime from 61,291,802,211 to 61,292,175,971 ns (+0.0006%) and no figure of this section
at the precision given.

**The paper's AND is one period of 25 µs.** With six factories at 150 rounds per state, a `|CCZ>` arrives
every 150/6 = 25 µs, and one lattice-surgery step at d = 25 is also 25 µs (l.1192): a 33-bit addition is
32 states at 25 µs each (l.1195–1201).

**Ours: the adder's carry cell (`gidneyInterior`: one AND and three CNOTs) spans 504.6 µs.** Its timeline,
from the start times of its statements:

| Phase | From, to (µs) | Time (µs) | What runs |
|---|---|---:|---|
| wait for the `|AutoCCZ>` state | 0 to 150.0 | 150.0 | the state is requested at 250 ns, by the cell itself; the factory's latency is 150 µs; nothing else of the cell runs |
| teleportation | 150.0 to 208.3 | 58.3 | three two-body measurements side by side (25 cat rounds at 700 ns, then 25 rounds at 1,175 ns), their decodes, the transversal X readouts of the three `|CCZ>` blocks and of the six routing blocks under their guards, the frame updates |
| three CNOTs | 208.3 to 484.6 | 276.3 | two lattice-surgery CNOT gadgets one after the other (the second has two targets), three steps each: two merges of 47.7 µs (25 cat rounds, then 25 rounds at 1,175 ns) and the read-out of the gadget's own ancilla block by a third cat measurement and two decodes (37.5 µs and 46.7 µs) |
| tail | 484.6 to 504.6 | 20.0 | the last decodes, nine Z readouts, frame updates, releases |

So the cell is 20 of the paper's periods: 6 are the wait for a state and 14 are lattice surgery.

**The wait for magic states is 1.4 to 1.5 d of the 15.39 d (9 to 10%). A: our schedule.**
- The VM counts 809,092,407 magic requests per shot (797,082,926 `|AutoCCZ>`, 11,999,380 `|CCZ>`, 10,101
  `|T>`). Each is issued by the gadget that consumes it, at that gadget's start, and waited for inside it:
  809,092,407 × 150 µs = 1.405 d. In the carry cell and in the power product's AND (328.9 µs each) nothing
  else runs during the wait, so it is on the path.
- The machine declares six factories and the verdict reserves one (`service_reservations.factories: 1`): no
  two states are ever in production at once. The paper's 25 µs supply period is the six running in turn,
  each state produced while earlier gates run.
- **Measured by a counterfactual compile**: the same recipe on a machine whose magic states arrive after
  250 ns (hold and the three factory latencies) gives a prime of 55,332,051,711 ns against 61,291,802,211 ns:
  **−9.7%, about 1.50 d**. A 6-bit lookup goes from 87.5 ms to 78.2 ms, a 32-bit addition from 39.5 ms to
  34.9 ms. That machine is not a point; it bounds what requesting states ahead can remove.
- Removing it needs a state requested one gate ahead. The `.qec` pass `prefetch-magic` moves a gadget's
  leading request to its callers, but only for a call in straight-line code: on this program it leaves
  `gidneyFirst`, `gidneyInterior` and `gidneyLast` as they are, because their calls stand in a loop
  (`Qec_magic_in` accepts no delivery there; its Lean law for a loop is not proved). In the listing a call
  is placed after everything its footprint shares with the statement before it, whole span against whole
  span, and the power product's AND loop is not pipelined either (its trip has more than the pipeliner's
  256 items). Not built. The next state's nine blocks would be held while the current gate runs, and a
  loop whose trips overlap is charged every overlapping trip's whole peak by the VM: more qubits at the
  peak, not measured.

**The CNOTs are 55% of the carry cell. A: our lowering and surgery model.** The paper's adder time counts
only the states (l.1195–1201); its mock-up fits a cell in one period. Ours lowers the cell's three CNOTs to
two CNOT gadgets of three surgery steps each. Three things make them long, none of them built or sized over
the whole program:
- a merge is 25 cat rounds (17.5 µs) and then 25 rounds (29.4 µs), where the paper's surgery step is the 25
  rounds alone;
- each gadget reads its own ancilla block out by a cat measurement (16.3 µs and two decodes), although the
  block is released afterwards and a transversal readout would do, as the template's ports already get;
- the gadgets exist at all: folding the CNOTs into the Pauli products of the AND's measurements, as the
  paper does for its Clifford gates (l.1500), would remove them. That is a change of the program or of its
  lowering, with its proofs.

**The logical-ancilla round helper without routes: 58.50 s per prime instead of 61.29 s (−4.6%, about
−0.70 d).** A trial listing (`115ebbdd`, compiled 2026-10-10 on the program before the repair) drops the
routes of both surface round helpers, trusting the 46 calls of `surfaceRoundLogicalAncilla__Surface` that
the round-block check does not prove (section 2.10). `Tools/GapStudy/gap_tables.py` reads its prime at
58,500,503,600 ns against 61,291,802,211 ns for the adopted listing: a 6-bit lookup goes from 87.5 ms to
84.8 ms and an adder cell's rounds are unchanged. These are the listing's own declared times; the VM has
not validated that listing (its run needs more memory than the shared machine had free). So proving those
46 calls is worth about half of what the magic-state wait costs. 28 of the 46 were calls on blocks that a
compiler defect printed without `patch` (soundness finding S11, fixed in `e794b997`); with the fix the check
lists 18 unproved calls, 14 in `powerProductRelease` and 4 in `tailAfterPrimes`, each a call it does not
prove apart from another call's block.

**Validated on 2026-10-11: 14.69 d.** The check now proves those 18 calls (compiler `5e6ae851`; passes document,
F68), and the recipe without `keep-routes` compiles in one pass with no round helper of the surface code
routed. On 1,055,000 qubits the VM refuses that listing (its peak is 1,055,525). On 1,056,000 qubits it
validates at 1,269,245,457,103,649 ns against 1,329,924,602,133,029 ns at the point before: −4.56%, 0.70 d.
One prime is 58,495,724,260 ns. This is the current point, [`Counterfactual_q1056k_ancilla_local`](../Inputs/Counterfactual_q1056k_ancilla_local/README.md).

**`adaptive-pitch`: −1.0%.** The current recipe with that existing option gives a prime of 60,658,936,114
ns (listing `8050a72a`, not run through the VM): the transversal 25-trip loops run every trip at once. The
AND loops are unchanged.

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
33 × 241 = 7,953 qubits per instance, **about 55,700 for the seven**, which the
points up to `PaperMachine_q1M` do not charge. The outer cycle's time is not on the critical path, so the
runtime figure does not depend on it.

**Charged 2026-10-10** ([`Counterfactual_q1051k_ws`](../Inputs/Counterfactual_q1051k_ws/README.md)).
`scripts/generators/make_yoked_code.py --workspace` declares the 33 workspace patches in the code
(`YokedSurface2D_d11_w16_ws` [[34969,194,44]]):
- their checks join the inner phase;
- their logical Z joins the outer phase, so k and the distance are unchanged.

This adds 7,986 qubits per instance, 55,902 for the seven. The maintained baseline becomes 1,006,543, above
one million before any ancilla is requested, and the staged compiler refuses the paper's machine. At
1,051,000 qubits the VM validates 1,050,388 peak qubits and 19.05 d. The 0.18 d over `PaperMachine_q1M` comes
from the cold accesses: their merged rounds run the larger block (2.8).

### 3.4 On the paper's machine: 1,000,000 qubits (measured 2026-10-09)

**Result.** A variant of our program, compiled with one more opt-in compiler option, is validated by the
installed VM `9dabe3ba` on the installed paper machine (`Inputs/Paper/paper.machine`, md5 `99fe35c6`: its
own 1,000,000 qubits, and `factory_autoccz` the only contract of ours):
1,629,848,364,870,939 ns = **18.86 d**, **994,486 peak qubits**. **Installed 2026-10-10** (owner decision):
the specs and their Lean proofs in `bdd1c8cc`, the point in
[`Inputs/PaperMachine_q1M`](../Inputs/PaperMachine_q1M/README.md) (listing `09d6efea`, the same verdict to the
nanosecond and the qubit).

The installed program cannot be admitted there: its maintained baseline alone, 1,070,545, is above the
limit (`../README.md`, "Why the paper machine refuses our layout"). The 96 gradient blocks of section 4 are
the one register no phase of the modular exponentiation uses, so the variant removes them.

**The variant** (measured from `D:` scratch with `make_variant.py`, md5 `f337e3f4`). The phase gradient reuses the
discrete-log register's blocks, which the modexp's proved `ensures` leaves |0⟩ at every offset. The
separate Hot1 region `[0, expBase)` is gone. Three preconditions change:
- `main.spec.prog`: `gradBase = dlogBase ∧ gradBits ≤ D`, in place of `gradBase = 0` and
  `gradBase + 3*gradBits ≤ expBase`;
- `gGradientPrep.spec.prog`: no `gradBase = 0`;
- `gQftMeasure.spec.prog`: the gradient lies on either side of the measured range.

Every base moves 96 lower (`top` = 1,695), and the layout loses its Hot1 line. The chain compiles it
unchanged: `.qppm` `e9b17586`, cold `.qec` `fb789116`.

| | Installed point (1.5M machine) | Variant, 1.03M machine | Variant, 1M machine, `program-room` |
|---|---:|---:|---:|
| hot blocks | 511 | 415 | 415 |
| maintained baseline (data + measure) | 1,070,545 | 950,641 | 950,641 |
| the modexp's private peak (= the program's peak above the baseline) | 43,845 | 74,008 | 43,845 |
| VM peak | 1,114,390 | 1,024,649 | **994,486** |
| runtime | 19.21 d | 18.86 d | **18.86 d** |
| listing md5 | `f19ee683` | `d99fca9e` | `bd61dc28` |

Every staged checker passes on both variant listings: C2 0 unverified; C5 34,020 separations, 0 not
proved; C6 1,057,088 trip pairs, 0 not proved. The recipe is the current point's, with `peel-first`. The
loose system specification (`cb8b7d5d`) is `Tools/Staged/make_paper_machine.py`'s for the variant's `.qec`.

**Two refusals on the way, both ours (A).**
- **Without `program-room`, the compiler refuses at 1,000,000.** The refusal reads "a call of `gQftMeasure`
  holding 70216 ancillas exceeds the live-qubit budget 49359". The program's room is
  1,000,000 − 950,641 = 49,359. The loose system specification gives every gadget `qubits: 10¹²`, and the
  staged compiler takes a gadget's contract as its packing budget, so each gadget was packed as if qubits
  were free. The compiler also charges each packed item its peak over the item's whole window, so two
  packed items whose peaks fall at different times count at once: 70,216 where the VM bounds the same
  gadget by 43,845 (it runs alone at the top level of the installed point). `program-room` caps every
  authored gadget's budget by the program's room (`docs/design/QEC_TO_SYS_PASSES.md` §4.6a); C6 and the
  VM judge the result as before.
- **Compiled for 1,030,000 without the option, the VM refuses the same listing at 1,000,000:**
  "reservation 1024649 exceeds limit 1000000". The VM's per-gadget measurements (`--report-contracts`)
  place the peak in loop 4: the modexp borrows every data qubit except the six stream-to blocks
  (472,457), so its private peak is 546,465 − 472,457 = 74,008 there and 516,302 − 472,457 = 43,845 at
  the installed point. The 30,163 between them is all in `gLoop4Step` (169,633 against 139,470). With 96
  fewer maintained blocks, `reserve-maintenance` reserves less of the gate, decoder and bandwidth
  services. The scheduler spent the freed capacity packing loop 4 tighter, up to the 1,030,000 it was
  given. With the program's room as the budget, it packs loop 4 as at the installed point (139,470), and
  the runtime is the 1.03M listing's to 0.01%.

**Attribution against the paper's 897,864.** +96,622 in all, inside the paper's own one million:

| Region | Paper (l.1166–1174) | Variant on 1M | Change | Class |
|---|---:|---:|---:|---|
| cold storage | 1,280 × 430 = 550,400 | 7 × 61,758 = 432,306 | −118,094 | A: whole instances, our patch accounting, and the outer-check workspace we do not charge (3.2, 3.3) |
| hot storage | 131 × 1,352 = 177,112 | 415 × 1,249 = 518,335 | +341,223 | A: stride 3 and registers kept live for the whole run (section 4, less the gradient). 21 of the 284 extra blocks are the paper's own formula (section 5) |
| compute: factories, workspace, cold accesses | 7 × 18 × 1,352 = 170,352 | 43,845 (the VM's peak above the baseline) | −126,507 | A: on demand, one factory at a time |
| **total** | **897,864** | **994,486** | **+96,622** | |

At our accounting the uncharged outer-check workspace (3.3, about 55,700) would put the variant at about
1,050,000. With it, the variant fits only if one more source of ours goes: the stride-3 registers or the
whole-instance cold accesses.

**The install (2026-10-10).** Two of the measured variant's spec lines were not provable, and the install
corrects them. Neither changes a resource figure; the cold `.qec` differs only in one `requires` line:
- `gQftMeasure` with the gradient above the measured word also needs it below `top`:
  `(gradBase + 3*g ≤ base ∨ (base + w ≤ gradBase ∧ gradBase + 3*g ≤ top))`.
- `main`'s `ensures` claimed the whole discrete-log rail 1 reads zero, but its first `gradBits` cells now
  hold the gradient. The rail now starts at `dlogBase + 3*gradBits + 1`.

The Lean repair (`bdd1c8cc`, 43 files) has four parts:
- the readout's geometry carries the disjunction;
- the placed adder is shown to leave every wire outside its band alone, below the band as well as above,
  so the readout proofs hold at any gradient base;
- the top chain prepares the gradient at `dlogBase`, where the post-modexp label reads zero;
- the witnesses and the paper point move to the new bases.

`FormalRV.Targets.Gidney2025` builds with every `#verify_clean` accepted.

## 4. Logical qubits

The paper's peak (l.1167, `tbl:subroutine-qubit-tallies`) is loop 4: m + 3f + 2ℓ + len m live qubits, with
m = 1,280 in cold storage. Our program's register layout (`Gidney2025.prog` header) gives every register its
own range for the whole run. The table is the layout this study started from. Since 2026-10-10 the phase
gradient shares the discrete-log register's blocks (3.4), so its 96 blocks are gone: 1,695 declared, 415
hot.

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

The 380 hot blocks above the paper's stated 131 split exactly:

| Cause | Blocks | Class |
|---|---:|---|
| the phase gradient is maintained for the whole run; it serves only the final frequency measurement | 96 | A |
| stride 3 on registers the paper counts at width 1 at its peak: dlog 102 against ℓ + len m = 32, residue 69 against ℓ = 21 | 118 | A |
| the helper register (loops 3 and unloop 3 only) is maintained through loop 4 | 69 | A |
| address and power-product workspace in hot storage (the paper's compute region holds it) | 70 | A |
| the accumulator: (f + 2) × 3 = 105 against 3f = 99 | 6 | A |
| the paper's own formula gives 152, not the stated 131 (section 5) | 21 | paper |
| **total** | **380** | |

The registers each phase uses (`gOnePrime.prog`): loop 1 dlog, address and power products; loops 2 and 2⁻¹
dlog; loop 3 and unloop 3 dlog, residue, helper, address and power products; loop 4 residue, accumulator,
address and power products, with dlog live across the prime. With blocks allocated per phase, the hot peak
would be loop 3's live set, not the union of all phases: dlog 102, residue and helper 138, address and power
products 70, accumulator 105, **415 blocks**. That removes only the gradient (96). Against the paper's
loop-3 tally (f + 4ℓ + len m = 128 hot qubits) the rest is the stride-3 interleaving: every register keeps
its adder temporaries all the time, where the paper allocates them only during an addition.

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

## 6. Counterfactual measurements

Each run changes one input of the current point, recompiles the listing with the same staged recipe
(compiler at `56aed46a`), and has the installed VM `9dabe3ba` validate it on the same 1.5M-qubit machine.
A run takes about 40 min of compile and 7 min of VM.

| Run | Change | VM verdict | Runtime | Against 28.42 d | What it shows |
|---|---|---|---:|---:|---|
| factories at 25 µs | `magic_state_latency_ns` and `factory_ccz` latency 150,000 → 25,000 ns | RESOURCE_VALIDATED, 1,116,399 peak qubits, services unchanged | 27.90 d | −0.52 d (−1.8%) | The factory wait is minor. Power-product ANDs already request their state early; only the adder cells wait (additions −5.7%). |
| transversal port readouts under the layout (compiler change, branch `g25-gap-constructions`, `ca1c3c96`) | `dead-port-read` was off whenever a layout file is in use; every port is a hot `LogicalAncilla` block of the ancilla code, so a dead port is read out in one round instead of by a merge. 75 of 373 merges become readouts | RESOURCE_VALIDATED, 1,116,093 peak qubits, services unchanged; C2 0 unverified, C5 and C6 0 not proved | 25.84 d | −2.58 d (−9.1%) | **Ours removed.** The corpus oracle renders every other program byte-identically. |
| corrections by AutoCCZ (S-ACCX), with the transversal readouts | `progc --accx`: each Toffoli consumes a `|AutoCCZ>` state, whose fixups become readout bases chosen after the decode (the method the paper cites, l.1346); the chain now reads both arms of a routing pair out (`ca1c3c96`) | RESOURCE_VALIDATED, 1,114,390 peak qubits, one factory at a time; C2 0 unverified, C5 and C6 0 not proved | 20.78 d | −7.64 d (−26.9%) | **Ours removed.** `powerProduct(6)` 74.3 → 22.7 ms; a 6-bit lookup 160.3 → 101.1 ms; an adder cell 1,171 → 523 µs. |
| the adder's first cell (finding) | `gidneyFirst`'s Toffoli is not matched by the S-CCX/S-ACCX window (its depth-1 `Z_t` is merged away upstream), so it stays a seven-T Toffoli with guarded CZ fixups, 944 µs. The ripple loop clocks every trip at its longest arm, so all 31 trips pay 944 µs although 30 run the 523 µs cell. | with the staged option `peel-first` (the first trip split off; on top of the two rows above): RESOURCE_VALIDATED, 1,114,390 peak qubits; C2 0 unverified, C5 and C6 0 not proved | 19.21 d | −9.21 d (−32.4%) | **Ours removed.** The first cell itself still waits for a seven-T Toffoli; matching it needs a window variant without the depth-1 `Z_t` and its Lean identity. |
| no routing latency | `route_latency_ns` 100 → 1 ns (0 is refused; the paper models no routing; our surface round pays 100 ns of it) | RESOURCE_VALIDATED, 1,102,732 peak qubits | 55.85 d | +27.43 d (+96%) | **Not a usable counterfactual, and a finding about our compiler (A).** On this machine the staged compiler emits a slower round template (1,635 ns instead of 1,175; a seam step of 1,327 ns instead of 700) and pipelines less (C6 orders 177,531 trip pairs instead of 878,122). Its choices are not monotone in the machine's latencies. Read from the listing, routing is 100 of every 1,175 ns round (8.5%). |
| 10× routing bandwidth | `qubit_routing_bandwidth` 121,680 → 1,216,800 qubits/µs (the derived limit is saturated by the fan-out merges) | refused by the compiler: `reserve-maintenance` then derives background maintenance needing 508,760 parallel gates, above the machine's 461,136 | — | — | **Not a usable counterfactual.** Like the route run, the compiler's derived contracts are not monotone in the machine. |
| measured fix-ups at one half (analytic) | each `when` fix-up block counted at the paper's expectation instead of as taken; the blocks are serial in their steps, so the listing gives this exactly | not a VM run | 26.44 d | −1.98 d (−7.0%) | The bound against the expectation is F; this is what the paper's accounting would charge. |
| the paper's machine | the phase gradient reuses the discrete-log blocks (a `.prog` variant), with `peel-first` and the new option `program-room`; the paper machine at its own 1,000,000 qubits | RESOURCE_VALIDATED, 994,486 peak qubits, one factory at a time; C2 0 unverified, C5 and C6 0 not proved | 18.86 d | −9.56 d (−33.6%) | **The paper's machine admits our schedule** once the gradient's 96 blocks go (3.4). Both refusals on the way were ours: loose gadget contracts, and a packed segment's profile charged at its items' peaks. **Installed 2026-10-10** ([`PaperMachine_q1M`](../Inputs/PaperMachine_q1M/README.md)). |

Measured 2026-10-10: the cold code with its outer workspace patches (3.3): 1,050,388 qubits and 19.05 d on
1,051,000 qubits; refused at 1,000,000.

Measured 2026-10-10 against that point (19.05 d), staged compiler with the same recipe, installed VM
`9dabe3ba`, the listing's header raised to 1,100,000 qubits:

| Run | Change | VM verdict | Runtime | Against 19.05 d | What it shows |
|---|---|---|---:|---:|---|
| streaming decoder | `decoder_bandwidth` 624 → 15,600 bits/µs (×25: a 25-round decode's input costs one round, as for a decoder that keeps pace with the syndrome stream, the paper's 10 µs reaction time) | RESOURCE_VALIDATED, 1,050,388 peak qubits | 15.13 d | −3.92 d (−20.6%) | **Ours (A): our decoder model** charges a decode's whole input after its last round. Per prime 76.05 → 60.40 s: streaming between cold and hot −6.16 s (each cold access decodes the whole yoked block's syndrome through one decoder), lookups −6.04 s, fix-ups −1.52 s, additions −0.81 s, phaseups −0.69 s. |
| merged surgery rounds | `merge-windows` and `layered-windows` (2.9) | RESOURCE_VALIDATED, 1,057,940 peak qubits | 19.64 d | +0.59 d | On our decoder model a window's outcome waits for its merged decode; the serial merge's does not. |
| both | the two rows above together | RESOURCE_VALIDATED, 1,057,940 peak qubits | 15.05 d | −4.00 d (−21.0%) | Against the streaming decoder alone, the windows save 0.08 d (0.5%). |
| streamed decodes, constant latency | `stream-decodes` with `decoder_latency_model: 10000 ns` (the compiler and VM of the decoder-latency change; MachineSpectable.md §7h): every syndrome decode is decoded while its rounds run, and reacts 10 µs after its last round, as the paper assumes | RESOURCE_VALIDATED on 1,051,000 qubits as compiled, 1,050,388 peak qubits, 689 decoders | 15.01 d | −4.04 d (−21.2%) | The bandwidth row above, now as a model rather than a scaled constant: per prime 59.93 s. |
| streamed decodes, latency growing with the input | the same with `decoder_latency_model: 10000 + 1000*n/624 ns` and the machine's `decoder_window_rounds: 10`: each job of 10 rounds takes 10 µs plus its bits at 624 bits/µs, about 20 µs | RESOURCE_VALIDATED, 1,050,388 peak qubits, 1,107 decoders | 16.11 d | −2.94 d (−15.4%) | Per prime 64.30 s. Which latency function to install is the machine's statement, not the compiler's. **Installed 2026-10-10** (owner decision; [`Counterfactual_q1051k_stream`](../Inputs/Counterfactual_q1051k_stream/README.md), listing `ac2198b9`). |

Measured 2026-10-10 against the installed stream point (16.11 d, 1,050,388 qubits), the VM `bdc535d0`:

| Run | Change | VM verdict | Runtime | Against 16.11 d | What it shows |
|---|---|---|---:|---:|---|
| data rounds without routes | the cold `.qec` made with `prepare_qec --opt family-extents` (`c2fe0a9d`: 26 gadgets gain `requires` conjuncts, nothing else changes); the round-block check then proves all 183 calls of the data round helper, so `keep-routes` names the logical-ancilla helper only (listing `6e1713a3`) | refused on 1,051,000 qubits: the peak is 1,054,214. RESOURCE_VALIDATED with the listing's machine line at 1,100,000: 1,054,214 peak qubits, 1,124 decoders | 15.35 d | −0.75 d (−4.7%) | **Ours (A): the proof gap is closed for data rounds, and using it is a choice.** **Installed 2026-10-10** (owner decision; [`Counterfactual_q1055k_local`](../Inputs/Counterfactual_q1055k_local/README.md)): compiled for 1,055,000 qubits the listing (`b93a846d`) is validated as compiled at 1,326,484,148,796,855 ns = 15.35 d and 1,054,214 peak qubits; one prime 61.29 s against 64.30 s. Re-recorded 2026-10-11 on the repaired program (listing `e6f8a2ca`): 1,329,916,489,866,629 ns = 15.39 d, the same peak, the same prime. Rounds that no longer queue for the routing service overlap more, so 3,826 more qubits are live at the peak. The logical-ancilla round helper still keeps its routes (46 of its calls are not proved, below), and the routing service stays saturated. |

What the round-block check still does not prove, all for the logical-ancilla round helper (every call it
reads is printed with `SYSC_L2B_ALL=1`):
- `gidneyCompare`, 28 calls: the block is requested as 625 plain ancillas and initialised by H gates, with
  no `patch` tag, so the check has no encoded block to tie the call to. This is how the compiler and the VM
  model the preparation of a block, not a missing proof.
- `powerProductRelease` 14 and `tailAfterPrimes` 4 calls: another call of the helper is not proved apart
  from the block in space or in time. The addresses are `254432*(q63*M + q64 - 1)` against `254432*k*M`
  with `M = 2^(k-1) - 1`; that they differ needs the growth of `2^x` and of a product, or the closed form
  of a sum of loop steps.
A helper keeps every route when one of its calls is not proved.

Since 2026-10-11 the check proves all of them (compiler `5e6ae851`): the 28 of `gidneyCompare` with the `patch`
tag restored (soundness finding S11), the 14 with the product `(k - q63 - 1)*(2^(k-1) - 1) >= 0`, the 4 by
comparing the printed times of two trips. The listing without a routed surface round helper is validated at
14.69 d on 1,056,000 qubits (section 2.11).

The constructions that would remove the largest terms of ours are not in our program: the paper's adder
block (2.6), wandering ANDs in lookups and phaseups, fan-out merges whose rounds do not grow with their
weight, and cold accesses that merge only the accessed inner patch (2.8).

## Reproduce

From the repository root, with the point's listing joined (`python scripts/program_sources.py join
FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1500k_parity/Gidney2025.sysprog g25.sysprog`)
and `C=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q3M_cdb`:

    python -X utf8 FormalRV/Audit/Gidney2025/Resource/Tools/GapStudy/gap_tables.py g25.sysprog $C/execution.cold.inputs
    python FormalRV/Audit/Gidney2025/Resource/Tools/GapStudy/calltree.py g25.sysprog $C/execution.cold.inputs gidneyAddNoCarry__Hot2 --depth 1

The first prints the tables of 2.3–2.5. The second opens any gadget at the arguments of its first call
(`--bind` sets a loop variable; `--min-ns` hides small items). The AND timeline of 2.6 is the start times in
`gidneyInterior__Hot2.sysprog` of the listing's stage folder.
