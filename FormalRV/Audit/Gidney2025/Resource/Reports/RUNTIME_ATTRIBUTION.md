# Gidney2025 runtime attribution (2026-10-03, no VM figure yet)

[Back to resource index](../README.md) · [Faithfulness ledger](FAITHFULNESS_LEDGER.md)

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
