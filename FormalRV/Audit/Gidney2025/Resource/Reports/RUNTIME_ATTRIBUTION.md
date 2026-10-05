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
