# Gidney2025Fixed: Gidney 2025's program, verified at 42 days instead of 188 days

**The audit of Gidney 2025 verifies 188 days for one factorization. The same program text, at the
Ekerå–Håstad tradeoff `s = 1` and larger code distances, is verified at ≤ 41.96 days.** The
[Gidney2025 audit](../Gidney2025/README.md) bounds the expected time to collect the nine useful
samples the paper's post-processing needs at 188 days, against the paper's 4.96 days. The gap is
×37.8: ×1.06 because the audit proves a run a useful sample with probability `0.9252` (the paper's
linear count gives 0.978 and does not follow from its deviation bound), ×13.49 because a verified
run takes 6.79 days (the paper estimates 12.07 hours), and ×2.65 from the idle errors of that longer
run (`Λ = 1.045`). These are at Gidney2025's instance of 2026-11-02 (20,980 primes); at its
21,696-prime instance the figure was 201 days. Until 2 November 2026 the audit proved only one good pair a run at `1/8` (×7.83),
and its figure was 4.08 years.
Gidney2025Fixed runs the same program through the same compiler, VM and proofs, and changes only
what Gidney 2025 leaves free: the tradeoff `s`, the code distances and the machine. The machine's
times that grow with the distance grow with it: the CCZ factory's six lattice-surgery periods, `6d`,
and the decode, the paper's 10 µs at `d = 25` scaled with the syndrome volume of a `d`-round window.

[Resource findings](Resource/README.md) · [Inputs](Resource/Inputs/README.md) · [Layer runtimes](Resource/Runtime/README.md) · [Semantic proofs](Semantic/README.md) · [All audits](../README.md)

## The result

| | Gidney2025 audit of record | Gidney2025Fixed |
|---|---|---|
| Program | `Gidney2025.prog` | `Gidney2025Fixed.prog` = `code surface d=27` + a `use` of `Gidney2025.prog`; the parsed source and logical stage are Gidney2025's (Lean, by `rfl`) |
| Ekerå–Håstad tradeoff | `s = 8`: `mx = 1152`, `my = 128`; nine useful samples | `s = 1`: `mx = 2028`, `my = 1005`; one run recovers |
| Event a run is judged by (Lean) | one useful sample of the multi-run recovery, `≥ 0.9252` | **the recovery itself** (GidneyEkera2021's event), `≥ 0.887` before logical faults |
| Residue system | 20,980 primes, `∏ p ≥ N^214` | 50,064 primes, `∏ p ≥ N^506`, `2^35·|∏ p bmod N| < N` (certified in Lean) |
| Hot / cold code | surface `d = 25` / 2D-yoked, inner `d = 11` | surface `d = 27` / 2D-yoked, inner `d = 13` |
| Machine | 1.05 M qubits, 1,550 decoders | 3.6 M qubits (the paper's per-tile rule on a larger board), peak 2.29 M used; 6,748 decoders (two per patch) |
| Decode; CCZ factory | 10 µs; 150 µs | 12.598 µs = 10 µs·(27/25)³; 162 µs = 6d |
| **Time per run** (VM, strict `--require-specs`) | 6.79 d | **32.71 d** (2,826,285,906,761,919 ns) |
| Logical-fault budget `Λ` of a run | 1.045 | **≤ 0.129** |
| **Success per run** (Lean) | ≥ 0.3253 for one useful sample | **≥ 0.7796 for a recovery** |
| Expected runs | ≤ 27.67 for nine samples | **≤ 1.2828** |
| **Expected time to factor** | 188 days | **≤ 41.96 days** |

The compiled stages above the System row, each a checked longest path at the point
([layer runtimes](Resource/Runtime/README.md)): the program 17.76 h, its PPM program 182.33 h, its QEC
program 211.39 h, then the System row's 32.71 days on the finite machine.

Both columns use the same evidence: a strict VM verdict for the time of a run, and a Lean theorem
for the success of a run under independent stochastic logical faults at stated rates, charging
every logical qubit for every round of the run. Gidney2025Fixed's rates are Gidney 2025's own,
extrapolated to the larger distances more conservatively than the paper's own fits
([`StochasticSuccess`](Semantic/Compilation/StochasticSuccess.lean)). The cost is in qubits,
decoders and time per run: the machine has 3.4 times the audited machine's qubits (2.29 M used at
peak, 2.2 times its 1.054 M), twice its factories, 4.4 times its decoders and 3.6 times its classical
bandwidth, and a run takes 4.7 times as long. The expected space-time volume (machine qubits ×
expected time) falls from 4.3 to 0.41 megaqubit-years. Both stay above the paper's own figures: under
a million qubits, 4.96 days. With the paper's 10 µs decode, 150 µs factories and one decoder per
patch the same point ran 31.99 days per run, 40.92 days expected: the scaled times cost 2.3%.

## How the gap closes

1. **Distance alone does not reach a week.** At the paper's `s = 8`, a run of the same program at
   `d = 27` with inner yoked distance 13 takes 7.711 days (step 1, VM-validated). The idle error falls
   tenfold, `Λ ≈ 0.03`, and a run yields a useful sample with probability about `0.90`
   (Gidney2025's `PaperPointMultiRun`: `0.9249` before faults at that 21,696-prime instance, `0.9252` at the 20,980-prime one). Nine samples then take about 10
   runs, roughly 77 days. (Until 2 November 2026 the audit proved one good pair a run at `1/8`, and
   this step read 74 runs, roughly 1.6 years.)
2. **`s = 1` replaces nine samples by one recovery.** The paper's Assumption 2 is per shot:
   "masking … multiplies the expected number of shots by `1/(1 − S)`". So Lean can judge a run by
   recovery itself: the Ekerå–Håstad tail bound gives `1 − ehTail ≥ 0.9965`
   ([`Shor/EkeraHastad/Normalization`](../../Shor/EkeraHastad/Normalization.lean)), and the
   masked program's mass is then `≥ 0.887`
   ([`PointSuccess`](Semantic/Validation/PointSuccess.lean)). The price is work: 506 windows
   instead of 214, and 2.3 times as many primes.
3. **Distance and machine for the longer run.** A run is now 33 days, so the idle error must fall:
   `d = 27` hot and inner `d = 13` cold give `Λ ≤ 0.129` over the whole run, and a recovery
   probability of at least `0.7796` per run.

## What still limits the time: the serial prime loop

One prime takes 56.4 s on the verified schedule (loop 1, the windowed discrete-log lookups, 42.6 s
of it). The prime loop is serial because the discrete-log register carries each prime's value into
the next. The prime-lane program `Gidney2025FixedLanes.prog` runs it as `K = 16` lanes of 3,129
primes, each lane with its own registers, at the same instance. It is not part of this result:

- **Proved in Lean:** its parsed top program meets Gidney2025's top row
  (`Semantic/Lanes/LaneTop.top_semanticL`), its `.qppm` is the pass chain's compilation
  (`Compilation/LaneArtifact`), and at its point every conjunct of its `requires` holds and a run
  recovers with probability at least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`
  (`Validation/LanePointSuccess.lane_point_success_fault`).
- **Compiled:** `Gidney2025FixedLanes.qec` (reproduced byte for byte) and a listing with the staged
  compiler's lane options ([Resource findings](Resource/README.md#the-prime-lane-program-k--16)).
- **Open: the VM verdict of the full listing.** The resource VM's walk of it needs more than the
  24 GB of the machine it was run on, so no time per run is verified. The schedule's own figure on
  the lane machine with the same distance-scaled times, 2.92 days per run (about 3.7 days expected
  at the point of record's success bound), is a projection, not a result.

## What is verified, and what is assumed

| Claim | Evidence |
|---|---|
| `Gidney2025Fixed.prog`'s gadgets and program, and `Gidney2025Fixed.qppm` with its printed row and noise block, are Gidney2025's | [`ArtifactIsG25`](Semantic/Compilation/ArtifactIsG25.lean) (`rfl` on the parsed files) |
| `Gidney2025Fixed.qppm` is the verified pass chain's compilation of `Gidney2025Fixed.prog` | Gidney2025's, transported (`artifact_is_the_compilation`) |
| Gidney2025's parsed `requires` holds at the exact numbers the VM reads, with 50,064 certified primes | [`PointRequires`](Semantic/Validation/PointRequires.lean), the witness `FormalRV/Shor/Witness/RSA2048ResidueL16` |
| Under the paper's Assumption 2 for the recoverable event, a run recovers with probability ≥ `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`; with the System row's locations at the rates stated, `Λ ≤ 0.129` and the probability is ≥ 0.7796 | [`PointSuccess`](Semantic/Validation/PointSuccess.lean) (`point_success_fault`), [`StochasticSuccess`](Semantic/Compilation/StochasticSuccess.lean) (`success_at_point`) |
| Every machine the study compiles on (step 1, the point of record, the lane program's) prices its distance-dependent times at `d = 27` from Gidney2025's machine of record at `d = 25` (decode `⌈10 µs·(27/25)³⌉`, decoder input `27² − 1` bits/µs, CCZ factories `150 µs·27/25`, the cultivated `|T>` unchanged), and the layer services charge them | [`Resource/Runtime/DistanceLaw`](Resource/Runtime/DistanceLaw.lean) (`every_machine_scaled`, `services_priced`; `paper_times_refused`), re-elaborated by CI |
| The listing meets every printed contract and the machine's capacities, in 32.71 days, on at most 2.29 M qubits | VM, default mode, `--require-specs` (2026-10-26, `RESOURCE_VALIDATED`; the same on the VM of record `0a2ebfcc`, 2026-11-10): [`Resource/Reports/PointOfRecord`](Resource/Reports/PointOfRecord) |

**Stated inputs and assumptions.** As in the Gidney2025 audit, the paper's Assumption 2 is a
hypothesis, here for the recoverable event. The fault budget's location counts are inputs to the
Lean budget, not derived in Lean: the `.qppm`'s printed `N_L` and `N_T` at the point
(`export_hierarchy --state-counts`), and the idle block-rounds from the VM's runtime and the
program's 424 hot and 16 cold blocks. The layers below the `.qppm` are assumed to realise the
rates and supply only the time of a run. The machine is ours: the paper's per-tile rule on a
3.6 M-qubit board, with 12 factories, two decoders per patch and 1 M qubits/µs of routing
([Inputs](Resource/Inputs/README.md)).
