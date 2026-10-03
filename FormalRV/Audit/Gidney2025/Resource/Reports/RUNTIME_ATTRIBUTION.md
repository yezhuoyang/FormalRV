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

## Not yet known

- Total runtime, and its split between lookups, additions, the phase-gradient preparation and the
  QFT measurement.
- The peak physical qubits of the hot-storage counterfactual.
- Decoder queueing: whether the derived reaction time stays near the paper's 10 µs at the listing's
  decode load, with 1,550 decoders at 624 bits/µs.
- Factory demand against six CCZ factories at 150 µs.
