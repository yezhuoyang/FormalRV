# Gidney2025 runtime attribution (2026-10-03, no VM figure yet)

[Back to resource index](../README.md) · [Faithfulness ledger](FAITHFULNESS_LEDGER.md)

This file is the history of runs and their attributions. The current point's gaps against the paper,
runtime included, are attributed in [GAP_ATTRIBUTION.md](GAP_ATTRIBUTION.md).

The paper's runtime is about 12 hours per shot (l.1151). This report will attribute the VM's
runtime to its causes, as `GidneyEkera2021/Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md`
does for GE2021. The VM has not yet produced a figure for the RSA-2048 listing. The list below
records what the runs have established so far, so the attribution starts from measurements.

## Inputs

- **Listing:** staged `.qec` → `.sysprog` of the generalized program at d = 25 with
  `--maintenance background` and the options
  `pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items`.
  This is GE2021's list without `peel-first`. Checkers C2, C4 and C6 accept it. It is 12.3 MB.
- **Machine:** `Inputs/Paper/paper.machine`. For runtime only, the hot-storage counterfactual with
  `qubits` raised is used; the paper machine refuses on qubit capacity (ledger, G-cold).
- **Execution inputs:** `Tools/Staged/make_paper_inputs.py`:
  - the scalars of the paper point;
  - `Pmod` and `Pm1` explicit (21,640 primes);
  - `Tanf` and `Tbar` as bounded tables (34-bit and 8-bit words);
  - the certified per-depth Clifford+T counts `ctDepthL`/`ctDepthT`, evaluated by Lean, for
    `synthBits`/`tSynth`.
- **VM flags:** GE2021's documented `FORMALRV_VM_STRUCTURE_LIMIT=4000000000` and
  `FORMALRV_VM_ACTUAL_SERVICES=1`.

## What the runs have shown

| Observation | Where | Effect |
|---|---|---|
| The paper machine refuses at once: 1,119,375 data qubits against 1,000,000 | initial reservation | no schedule is examined; cold storage is the cause |
| Trip counts read `Tanf`/`Tbar` bits (14 loops) | `gLoop1`, `gLoop3`, `gLoop4`, `gUnloop3` lookups | both arms of each bit test are charged (upper bound) |
| `cxCascade`'s loop has period 44,338 ns and width 177,349 ns, so its trips overlap in time | l.23380 of the listing | intended pipelining; the VM must prove the borrowed blocks of different trips disjoint |
| The symbolic walk cannot prove that disjointness when the groups are offset from different free parameters | `cxCascade` (targets vs controls), `powerProduct` (`qecParam66` vs `qecParam67`) | the VM walks `gLoop1`'s 214 trips one by one, each with an exact `powerProduct` walk, and repeats this inside `gOnePrime`. The cost is VM time, not program runtime. |
| At the concrete arguments the groups are disjoint | controls at blocks 96–1379, targets at 1721–1726 | the overlap is not real, and no schedule change is needed |

## First VM verdict (2026-10-04, hot-storage counterfactual machine)

- **Run:** the merged VM (bounded-table trips, constant-stack lists, deferred borrow disjointness)
  completes the symbolic walks of `cxCascade`, `powerProduct`, `gLoop1` and `gOnePrime`. It then
  refuses at listing line 35792 after 1,975 CPU s, with a peak of 6.1 GB:
  `GADGET_PROFILE_NOT_ADMITTED`, "gidneyCompare qubit_routing_bandwidth conservative upper bound:
  reservation 1311450 exceeds limit 121680".
- **What it means:** the routing demand the VM charges to one call of the comparison gadget, as a
  conservative upper bound, is 10.8 times the machine's routing bandwidth. That bandwidth is an
  extension parameter, derived from the paper's board: 90 routing patches × 1352 qubits, reconnected
  once per µs.
- **Classified (2026-10-04): the VM's bound, not the program and not the paper.**
  - formalrv-45 counted the listing line by line: 22 route ops, each alone in its own loop, give a true
    peak of about 12k qubits/µs.
  - The VM held a call's routing reservation over the call's whole span. A loop of 33 trips, each
    29.2 ms wide but routing only in its last 739 µs, was therefore charged 33 times.
  - With the owner-approved service-busy windows (`docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md`,
    2026-10-04 addendum), `gidneyCompare` alone charges 74,940 qubits/µs, which is admitted, and the
    full hot run passes line 35792.
  - The change is installed with the merged VM after the CainXu regression run.
- **GE2021's refusal of the same class is a different VM over-count (corrected 2026-10-04).** An
  earlier reading here called it real demand, and that reading was wrong. formalrv-71 showed that
  the leaf's member loop is split at trip 1,024 by a quotient in its address. The two regions each
  charge their flat peak of 168 × 14,570 over their whole horizon, and they double-count at the seam.
  The real peak is 168 trips. A staircase charge for split regions is being prototyped.
- **Expected next refusal on the hot counterfactual: gate capacity.** Maintenance alone is
  1,791 blocks × 602 gates = 1,078,182, against 461,136. This is the cost that cold storage removes
  (G-cold).

## Not yet known

- Total runtime, and its split between lookups, additions, the phase-gradient preparation and the
  QFT measurement.
- The peak physical qubits of the hot-storage counterfactual.
- Decoder queueing: whether the derived reaction time stays near the paper's 10 µs at the listing's
  decode load, with 1,550 decoders at 624 bits/µs.
- Factory demand against six CCZ factories at 150 µs.

## Cold-storage listing: first static attribution (2026-10-05, compiler-declared, not VM-validated)

- **Source.** The cold listing is compiled at 09a90a88 with `--layout` (Hot1 surface d=25 / Cold
  `YokedSurface2D_d11_w16` / Hot2 surface d=25), `--opt stream-z` and the staged options
  `…,late-items,min-arms`, on `paper.machine` (1,000,000 qubits).
- **Checkers.** C2, C4, C5, C6 capacity, C6 qubits (data register 536,207 plus live ancillas within
  1,000,000), K4–K6, L1, L2 and L3 accept it. C6 trips lists 114 overlapping-trip orders as not yet
  proved (hot cell against cold block); none is refused.
- **Status of the numbers.** The times below are the listing's own declared start times. The VM has not
  validated this listing yet.

One trip of `gLoop1` (one lookup-addition of loop 1) is declared at 0.937 s. That is
`step 32*(Σ … 40) + 936620084 ns`; it was 1.079 s before `min-arms`. With 214 trips per prime and
21,640 primes, loop 1 alone is about 50 days. The paper's whole budget is about 9.3 ms per
lookup-addition: 12 h over 21,640 × 214.

| Part of one trip | Declared time | Share |
|---|---|---|
| Stream 6 exponent qubits cold → hot: 6 × 4.064 ms, each with a distance-44 decode whose input phase is 2.215 ms | 24.4 ms | 2.6% |
| `powerProduct`, then the lookup over 64 entries at 7.840 ms per entry | 671 ms | 71.6% |
| `gidneyAddNoCarry`, the 32-bit addition | 63 ms | 6.7% |
| `mxDescending`, the X-basis measurement of the lookup output | 5 ms | 0.5% |
| `powerProductRelease`, the lookup uncompute, together with the stream back of the 6 qubits (6 × 4.064 ms if serial) | 172 ms | 18.4% |
| Closing `cxCascade` | about 0.7 ms | 0.1% |

Reading, to be confirmed by the VM run and a per-operation census:

- **Lookup and uncompute (about 87–90% of the trip).** Each table entry runs
  `for qecSpecial60 < 32 every 244999 ns` with a body guarded by the table bit: the 32 output bits one
  after another, 0.245 ms each, so 7.84 ms per entry. The word is fanned out serially by lattice surgery. The paper charges one multi-target operation per entry.
  This is the same class as GE2021's serial fan-out and is ours. No existing pass removes it: the staged
  option `fan-ladders` (S4) only replaces the ladder helper of a logical merge on a non-surface block
  (13 call sites here, 2,300 ns each), not a program-level fan-out onto logical targets.
- **Streaming (2.6% in, and up to another 2.6% back inside the uncompute row).** The paper leaves cold-to-hot streaming to future work (G-stream).
  Its cost here is 4.06 ms per exponent qubit, dominated by the distance-44 decode's input phase at
  624 bits/µs.
- **A staged-compiler over-count found on the way.** A minimum was charged its larger arm (`cxCascade`
  over `min(w1, m − j·w1)`), 3.55 s per trip in the hot listing. `min-arms` (09a90a88) fixes it.

## First whole-program VM result, cold storage with fused lookups (2026-10-06, counterfactual machine)

The independent resource VM (9351f04a) walked the whole program in 274 CPU seconds.

Reproducing: the inputs, stages and commands are in [`../Inputs/Counterfactual_q3M_cdb/README.md`](../Inputs/Counterfactual_q3M_cdb/README.md).

**Inputs**

- **Listing.** The fused cold program (`fuse-fanout` through the verified chain), compiled by the staged
  compiler at 1816cd96 with the long option list on `paper.machine` with `qubits` raised to 3,000,000.
- **Paper machine.** On the paper machine itself the compiler (F50) and the VM refuse the layout: data
  register plus maintenance measurement qubits come to 1,070,545 > 1,000,000.
- **VM mode.** `FORMALRV_VM_ACTUAL_SERVICES=1` (measured services), `--validate-resources`, and the
  abstract table-argument rule `FORMALRV_VM_ABSTRACT_TABLE_ARGS=1`.

**Verdicts**

- **As compiled (qubits 3,000,000, other limits the paper machine's):** `CAPACITY_NOT_ADMITTED`,
  `classical_data_bandwidth: reservation 943298 exceeds limit 922272`, at the root check. It is the only
  refusal.
- **With that one limit also raised (2,000,000 bits/µs):** RESOURCE_VALIDATED.

**Figures of the validated counterfactual**

| Quantity | VM bound | Paper or machine |
|---|---|---|
| Runtime | 5,455,734,410,801,514 ns = 63.1 days | about 12 hours per shot (l.1151) |
| Peak physical qubits | 1,329,658 | 897,864 claimed; 1,000,000 machine |
| `classical_data_bandwidth` | 943,298 bits/µs | 922,272 (2.3% over) |
| `qubit_routing_bandwidth` | 121,680 qubits/µs | 121,680 (at the limit) |
| `max_parallel_gates` | 382,946 | 461,136 |
| `ancilla_bandwidth` | 1,566,716 qubits/µs | 1,844,544 |
| decoders | 574 | 1,550 |
| CCZ factories | 3 | 6 |

**What the figures are, and are not**

- **Envelopes over the tables.** The VM lists them in the report. `Pm1[i]` and `Pmod[i]` are abstracted
  over their value range for 21,640 calls each, and the guarded trips on `Tanf` bits are charged as taken
  (148,197,568 and 16,662,800 arms).
- **Measured-services mode.** Gadget contracts in this listing are still the placeholder ones, so default
  mode with tight printed contracts is not yet available.
- **Decoders.** This listing predates derived decoder contracts. Its maintenance contracts say
  `decoders: 1`, which nothing checks. The derived figures are expected to be 1 per hot block and 22 per
  cold block.
- **Compiler state.** The listing predates the per-block decode cut (F53) and the member-distinctness fix
  for `lookupPP`. Its loop-1 lookup entry is 1.25 ms, where the current compiler gives about 0.58 ms.
  A compile at the current head is running.
- **Fused merges.** They are certified at one member and simulated for sampled masks. The Lean theorem of
  the fused leaf does not cover the empty selection.
- **Checker status.** C6 trips lists 145 trip orders as not proved; none is refused.

**Cross-checks**

- **Second source for the runtime.** The program's end computed directly from the listing's declared
  times at the same inputs is 5,455,734,410,801,514 ns. That equals the VM's runtime bound exactly
  (formalrv-39's `fast_span.py`; a compiler report line `program end at the parameter point` follows).
- **Routes are not independently checked.** The OCaml VM charges a `route` (bandwidth, latency, busy
  qubits), but it has no rule that a two-qubit gate between patches must have a completed route. For a
  paper-size listing that requirement is enforced only by the staged compiler's checkers (C4, L1, L2b);
  the Python VM, which has the rule, cannot walk listings of this size. This is a gap in the independent
  check, and it applies to GE2021 and CainXu2026 as well.

**Reading**

- **Runtime.** The 63.1 days is our compiled schedule, about 126 times the paper's 12 hours. Loop 1 alone
  is about 27.6 days at 0.515 s per iteration. The remaining gap is dominated by constructions the paper
  counts as one operation and our schedule serialises. It is not yet attributed item by item.
- **Qubits.** The 1,329,658 peak is with our 511 hot patches. See the ledger, A-hot.

## Whole-program VM result on the fixed VM (2026-10-07, paper machine with 1,500,000 qubits)

Reproducing: [`../Inputs/Counterfactual_q1500k/README.md`](../Inputs/Counterfactual_q1500k/README.md).

**Inputs**

- **VM.** `a10cb1c0`: the VM of the previous section plus the peak staircase (H), the reuse-by-translation fix (I) and the record-readiness fix (R1, R2).
- **Listing.** The same fused cold `.qec`, compiled by the staged compiler at `c0eb276e` with the full option list including `fan-ladders`, `derive-decoders`, `reserve-maintenance` and `local-rounds`.
- **Machine.** The paper machine with `qubits` raised to 1,500,000. Every service limit is the paper's, including `classical_data_bandwidth` 922,272 bits/µs and `decoder_window_rounds` 10.
- **VM mode.** Measured services, abstract table arguments on, as before.

**Verdicts**

| Listing | Options beyond the base list | Verdict | Runtime | Peak qubits |
|---|---|---|---|---|
| fan5 | `fan-ladders`, `derive-decoders` | refused: `classical_data_bandwidth` 939,534 > 922,272 | | |
| fan6 | + `reserve-maintenance` | validated | 58.54 d | 1,324,152 |
| fan7 | + `local-rounds` | **validated** | **4,939,112,097,804,232 ns = 57.17 d** | **1,324,152** |

**Services reserved by fan7, against the paper machine**

| Service | Reserved | Limit |
|---|---|---|
| decoders | 716 | 1,550 |
| `classical_data_bandwidth` | 907,062 bits/µs | 922,272 |
| `qubit_routing_bandwidth` | 121,680 qubits/µs | 121,680 (at the limit) |
| `max_parallel_gates` | 371,243 | 461,136 |
| `ancilla_bandwidth` | 1,545,984 qubits/µs | 1,844,544 |
| CCZ factories | 2 | 6 |

**Decode delay.** The compiler derives it; it is not taken from the paper's 10 µs.

| Blocks | Decoders | Rounds per decode batch | Oldest round's age when its decode ends |
|---|---|---|---|
| Hot surface | 1 | 9 | 20.6 µs |
| Cold `YokedSurface2D_d11_w16` | 22 | 6 | 319 µs |

Both delays are above the paper's assumed 10 µs.

**What the figures are, and are not**

- **Provisional.** The `.qec` comes from the uncommitted `fuse-fanout` pass. Its Lean proof does not cover the empty selection, and the fan-out leaf is not yet linked into the main soundness induction. The owner's decision of 2026-10-07 is a guarded block, then a recompile that replaces this result.
- **Envelopes over the tables.** As in the previous section.
- **Compiler checks.** All staged checkers passed with 0 not proved. C6 trips has 82 overlapping loops that it did not compare either way; the VM checked them.
- **Not yet counted in this section.** The located noise term with these location counts, and the item-by-item attribution of the 57.17 days.

## Final result with the proved fan-out pass (2026-10-08)

Reproducing: [`../Inputs/Counterfactual_q2M/README.md`](../Inputs/Counterfactual_q2M/README.md).

- **The program.** `fuse-fanout` is now installed in the compiler (`d1b6545a`), and proved end to end in Lean
  (`b1601828`, `3907f365`). Each fused fan-out block is guarded: it runs only when its table bits select a
  target. The compiler regenerates the `.qec` byte-identically.
- **The verdicts.** The VM is the installed VM plus A3 and the bounded-case rule, source sha1 `ff89f6cb…`.
  - On the paper machine with 1,500,000 qubits: refused only on qubits (1,602,223).
  - With 2,000,000 qubits: **validated, 4,939,112,097,804,232 ns = 57.17 d.** The runtime and every service
    are identical to the provisional fan7 result.
- **Open when recorded; attributed 2026-10-08** (ledger, 2026-10-08: VM over-approximation of the guarded blocks,
  not a compiler change). The VM's peak-qubit bound rose from 1,324,152 (fan7) to 1,602,223, with the schedule unchanged. It was
  not attributed yet: either the VM over-approximating the guarded blocks, or a staged-compiler change between
  `c0eb276e` and `432e1c2d`.

## Item-by-item attribution of the 57.17 days (2026-10-08, formalrv-cd)

Listing: the fan8 point, `../Inputs/Counterfactual_q2M/Gidney2025.sysprog` (md5 `c10687d4`).

**Method.**
- `GidneyEkera2021/Resource/Tools/gap_study/fast_span.py` evaluates the listing's declared start
  times and spans exactly at `execution.cold.inputs`.
- Its program end is 4,939,112,097,804,232 ns, the VM's runtime bound to the nanosecond.
- Gadget bodies are split with that tool's evaluator.
- Whole-program sums use `scripts/noise/noise_counts.py`'s call-tree evaluator. Each step-shape
  expression is substituted for the counted gadget, so a sum covers every call in the program.

**Where a shot's time goes.** 57.17 d = 21,640 primes × 228.22 s. The rest is minutes:
- 212.8 s for the final loop-1 pass and the vent clearing;
- 15.2 s before `gApproxModexp` starts;
- 104.0 s after it, for the gradient preparation and the Fourier readout.

| Per prime | Time | Share |
|---|---:|---:|
| `gUnloop3` (70 steps of 1.49 s, then cleanup) | 104.85 s | 45.9% |
| `gLoop1` (214 windows of 0.465 s) | 99.50 s | 43.6% |
| `gLoop3` (startup lookup, then 35 steps of 0.437 s) | 15.73 s | 6.9% |
| `gLoop4` (5 steps of 1.02 s) | 5.09 s | 2.2% |
| `gLoop2`, `gUnloop2` | 3.05 s | 1.3% |

The paper's own timing model charges 2 ms per addition, 2 ms per lookup and 1 ms per phaseup
(l.1196–1214). That gives 12.07 h per shot, about 2.09 s per prime: ours is about 109 times longer.

**One loop-1 window, 465 ms:**

| Part | Time | Share |
|---|---:|---:|
| `powerProduct(6)`, the lookup's 57 ANDs | 166.4 ms | 35.8% |
| `powerProductRelease(6)` | 145.3 ms | 31.3% |
| the 32-bit addition | 66.8 ms | 14.4% |
| cold → hot and hot → cold streaming of the 6 exponent qubits | 48.3 ms | 10.4% |
| the fused fan-out, 64 entries at 0.405 ms | 25.9 ms | 5.6% |
| X readout of the lookup output | 9.2 ms | 2.0% |

The fused fan-out did its job: the lookup proper was 7.84 ms per entry before fusion (2026-10-05)
and is now 0.405 ms. The window is now dominated by the power products that address it.

**One unloop-3 step, 1.49 s:**

| Part | Time | Share |
|---|---:|---:|
| the phaseup's masked phase flips: 2 × 22 trips of 14.0 ms | 616.1 ms | 41.3% |
| the measured fix-up (`when c[…]`): second lookup and comparison, reserved as taken | 398.9 ms | 26.7% |
| `lookupPP(6)` | 345.9 ms | 23.2% |
| the modular add-sub, readout and conditional addition | 98.0 ms | 6.6% |
| the phaseup's two `powerProduct(3)` and their releases | 29.9 ms | 2.0% |

**Two items are the shape of our schedule.** Neither changes the program or its counts.

1. **Uniform steps in the power products (A, staged compiler): 20.31 d.** Removed by the installed
   scheduler (`b95781ca`, 2026-10-09): the same listing now validates at 39.64 d, 17.53 d less.
   - `powerProduct` is printed as `for 1 <= l < k every 1059542*(2^(k-1) - 2) + 1449791 ns`. Every
     level is charged the widest level's 30 ANDs, although level `l` has `2^l − 1`.
   - `powerProductRelease` is likewise `for q < k every 774302*(2^(k-1) - 1)`: every level is charged
     31 releases, although the levels have 31, 15, 7, 3, 1 and 0.
   - At k = 6 that is 166.4 ms against 62.5 ms of AND work, and 145.3 ms against 45.4 ms.
   - Over the program the idle steps sum to 890,886,634,626,296 ns (products) plus
     863,621,875,118,492 ns (releases), that is **20.31 days, 35.5% of the runtime**.
   - Exact per-level steps would remove it: a `step` loop whose step reads the level, or unrolling the
     5–6 levels.
2. **One masked phase flip per output bit (A, program): 10.97 d removable of 11.48 d.** Removed by the installed rewrite (2026-10-09): one record-parity grid per phaseup. The program now validates at 28.42 d, 11.22 d less than with item 1 alone.
   - Each phaseup applies `maskedPhaseFlips` once per measured output bit, each pass under its own record.
   - That is 22 passes of 14.0 ms twice per unloop-3 step, and 34 passes of 7.0 ms twice per loop-4 step.
   - The flips are diagonal and commute, so the controller can XOR the selected masks and run one pass
     per phaseup. That is the paper's phaseup, one per uncomputation (l.1210).
   - It costs no Toffoli: `NT_maskedPhaseFlips` is 0. Only lattice surgery is saved.

Together, items 1 and 2 are 31.3 of the 57.17 days. They are additive, being different gadgets on the
serial path. Without them the same program would schedule at about 25.9 days.

**The rest is per-operation latency, against the paper's operation model:**
- **One AND is 1.06 ms; the paper's model is about 25 µs per CCZ.**
  - It requests its `|CCZ>` state and waits the 150 µs factory latency, because factories are requested
    on demand. The paper runs them continuously, one state every 25 µs (l.1192).
  - It then makes about 15 lattice-surgery merges in sequence, about 50 µs each (25 rounds of
    1.175 µs, plus decode).
- **A 32-bit addition is 66.8 ms; the paper charges 2 ms.** Our adder cell (forward 1.16 ms, reverse
  0.80 ms, per bit) is the same chain of sequential merges.
- **Streaming the exponent from cold storage is 2.59 d** (48.3 ms per loop-1 window). This is the
  paper's own open item (G-stream in the ledger).
- **Worst case against expectation.** The unloop-3 measured fix-up is reserved in every step, 6.99 d
  in all. The paper's count takes it at one half, which would be 3.50 d. A static schedule must
  reserve it unless the controller skips it at run time.

**What this does not establish.**
- These are the listing's declared times, which the VM validated as admissible. They are not a lower
  bound on any schedule of the program.
- The two removable items are estimates of the declared time each would save. Neither has been
  compiled and VM-checked.

**Measured 2026-10-09, both installed.** Item 1 alone gives **39.64 days** (the S-CCX point). Items 1
and 2 together give **28.42 days** on the 1.5M-qubit machine, against 57.17
([point](../Inputs/Counterfactual_q1500k_parity/README.md)). The estimate above was 25.9; the telescoped
level steps are slightly longer than the exact level sums. Details: the faithfulness ledger,
2026-10-09. With Toffolis through `|AutoCCZ>`, transversal port readouts and a peeled first adder
trip, three costs of ours the gap study measured, the point validates at **19.21 days**
([point](../Inputs/Counterfactual_q1500k_accx/README.md)).
