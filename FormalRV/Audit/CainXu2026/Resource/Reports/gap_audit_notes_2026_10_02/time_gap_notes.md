# time_gap — runtime gap of Cain–Xu 2026 time-efficient RSA-2048 and its attribution

Reader: dimension `time_gap`, 2026-10-02. Read-only on the repo. Scripts I ran (all small Python, no compiler/VM):

- `time_gap_rederive.py` (this scratchpad) — paper-side re-derivation, reads no repo file.
- `compiler/_scratch/cainxu-sys-20260926/breakdown.py te/sw/pk20_m1234/cx.sysprog te/rsa2048_zr.inputs program 0.0`
  → `time_gap_breakdown_pk20_m1234.txt` (this scratchpad; full span tree; about 4 minutes).
- `te/paper_floor.py` (prints only).
- `te/waterfall.py` was NOT re-run; its last saved output is `te/g33_b_waterfall.txt` (the 462.3 s kernel).

Paths below are relative to `C:\Users\yezhu\Documents\FormalRV`. "paper" = `Library/2603.28627/source/main.tex`.

Evidence levels: PROVED (Lean) / COMPILED (OCaml output) / VM (and mode) / MODEL (arithmetic estimate) / PAPER_TEXT / UNCONFIRMED.

---

## 0. Headline

| Quantity | Value | Level |
|---|---|---|
| Paper claim | RSA-2048 in 97 days, P = 1,160, ≈ 102,000 qubits | PAPER_TEXT (`main.tex:81`, `:228`, `:780`) |
| Lookup-additions in the modexp (our witness) | 504,192 = 2 · 606 · 416 | repo witness (`Resource/System/CainXu2026.inputs`: numMults=606, numWinMul=416) |
| Allowance per lookup-addition | 97 d · 86,400 / 504,192 = 16.622 s | MODEL (our division; the paper never states it) |
| Our compiled kernel (one `cxLaAt`) | 186.888 s | COMPILED by a scratch fork; VM count-only bound = same number |
| Ratio | 11.24× → 1,090.6 d for the modexp | MODEL (kernel × 504,192; the whole program is not compiled) |

The 11.2× is a statement about a schedule that (a) grants the paper's unconstructed parallel high-rate surgery
(H4), (b) runs on a machine with 10¹² qubits/gates/decoders, and (c) was replayed by the VM in count-only mode.
It is not a time on a 102k-atom machine. With H4 withheld an older compile reads 6,792 s (409×) (§3.4).

---

## 1. How the paper gets 97 days, and what "16.62 s" is

### 1.1 What the paper says

- `main.tex:81` `\newcommand{\trsatime}{97 days}`.
- `main.tex:218` (Fig. 3 caption): "the time-efficient architecture uses the circuit in Ref.~\cite{gidney2019how}. We
  emphasize that the time-efficient runtimes are based on the assumption that up to $P$ Toffoli gates are executed
  in parallel using high-rate surgery".
- `main.tex:228`: "We estimate the potential speedup by computing the time reduction from replacing $n$-bit serial
  quantum ripple-carry adders ... with parallelized carry-lookahead adders" and "projected runtimes of \tecctime\
  for \ecc\ ($P=130$) and \trsatime\ for \rsa\ ($P=1{,}160$)".
- `main.tex:751`: "we expect that the speedup between the ripple-carry and carry-lookahead adder is a reasonable
  proxy for the speedup of the full circuit." and "Similar linear-to-logarithmic-depth reductions are also possible
  in lookup tables~\cite{zhu2024unified}".
- `main.tex:755`: "Our goal is not to specify concrete circuits or instruction sets, but to provide an approximate
  resource estimate".
- `main.tex:763`: "a time cost per distillation of $8\times15n_\text{batch}$"; `:766`: "the total time cost of gate
  teleportation and fixups is therefore $3\taus = 2d$, where $d$ is taken to be 20"; `:768`: "for layers involving
  fewer than five Toffoli gates, we delay the fixups".
- `main.tex:780`: "We compute the factor speedup compared to the balanced architecture by comparing to the time cost
  of the ripple-carry adder, given by $\frac{2d}{3}\cdot25n$ and $\frac{2d}{3}\cdot2\cdot 15n$ for non-controlled and
  controlled addition, respectively. We take the ratio of these time estimates with the depth of the
  carry-lookahead adder, and take the average of the speedups".

So the 97 days is **not** a schedule. It is (a serial baseline) ÷ (an adder-only speedup factor), and the paper
gives neither the baseline number nor the factor. No lookup, unlookup, coset or QFT term appears anywhere in the
time-efficient appendix (grep for coset / Fourier / IQFT in `main.tex`: no hit).

### 1.2 My reconstruction (MODEL; `time_gap_rederive.py`)

Constants: τ_s = 2·20/3 cycles = 13.33 ms; factory batch 8·15·2 = 240 ms for P = 1,160 (`:763`, `:780`).

| Item | Value |
|---|---|
| GE2019 Toffolis, 0.3n³ + 0.0005n³ lg n at n = 2048 (`Library/1905.09749/source/main.tex:78`) | 2.62·10⁹ (abstract rounds to 2.7·10⁹) |
| Serial baseline at 25 τ_s per Toffoli (the uncontrolled ripple figure, `main.tex:641`) | 10,124 d (10,417 d with 2.7·10⁹) |
| Speedup needed for 97 d | 104 (107) |
| Ripple adder, 25n τ_s / 30n τ_s | 682.7 s / 819.2 s |
| Draper in-place CLA: Toffolis 10n − 6w(n−1) − 6⌊lg(n−1)⌋ − 12 (`Library/quant-ph.0406142/source/log-adder.tex:652-655`) | 20,342 → 18 factory batches |
| CLA time, 18 batches × 240 ms + (44 layers + 2 split steps) × 3 τ_s | 6.16 s → speedups 111 / 133, mean 122 → 83 d |
| Same with my 82-layer count instead of "4 log n" | 7.68 s → 89 / 107, mean 98 → 103 d |

97 d sits inside 83–103 d, so the reading "GE2019 Toffoli count × 25 τ_s ÷ mean adder speedup ≈ 104" reproduces
the claim to about ±10 %. I could not pin it exactly: the paper does not state the baseline, the layer sizes, or
whether distillation overlaps consumption. **UNCONFIRMED as an exact derivation; consistent as a model.**

Cross-check that the formula family is right: the balanced RSA figure (`main.tex:80`, 1×10⁴ days) is
6.5·10⁹ Toffolis (Gidney 2025) × 10 τ_s = 10,030 d.

### 1.3 The 504,192 count

- Witness: numMults = 606 = ⌈3029/5⌉, numWinMul = 416 = ⌈2077/5⌉, bits = 2077 = 2048 + cm (29); K = 2·606·416.
- GE2019's own formula (`Library/1905.09749/source/main.tex:698-706`): 2·n·n_e/(g_exp·g_mul)·(1025/1024) =
  496,756 plus an O(n_e lg n) padding term. 504,192 is 1.5 % above the leading term. ✔ consistent.
- `GAP_LEDGER.md:223-230` notes that the author's (GE2019's) padding is 38, not our 29, giving 2·606·418 = 506,616
  (+0.48 %). The kernel time does not depend on it.
- PROVED side: `GAP_LEDGER.md:266-275` records `Semantic/Validation/PaperPointRequires.lean` (`requires_holds`,
  K = 504,192) as built 2026-09-28; I did not re-build or re-open it.

### 1.4 What 16.62 s means inside the paper's own model

GE2019 has ≈ 2n + n·g_pad/g_sep + 2¹⁰ ≈ 5,196 Toffolis per lookup-addition
(`Library/1905.09749/source/main.tex:712`). At 25 τ_s each that is 1,732 s; ÷ 104 = 16.6 s. ✔ So 16.62 s is the
same number seen per lookup-addition. Its split under the paper's uniform scaling:

- adder share (4,172 of 5,196 Toffolis): 13.3 s — versus the paper's own CLA cost of 6.2–7.7 s. The paper's proxy
  therefore has slack on the adder.
- lookup share (1,024 Toffolis): 3.28 s = **0.24 τ_s per lookup Toffoli**. A unary-iteration lookup is a chain of
  1,023 Toffolis each consuming the previous AND; no surgery schedule runs a dependent Toffoli in a quarter of a
  surgery cycle. The lookup share is only reachable with the log-depth lookup of `zhu2024unified`, for which the
  paper provisions no qubits (`main.tex:774`: logical qubits = "the original compilation ... and ... $n-2\log(n)$")
  and counts no Toffolis.

---

## 2. Our 186.9 s, decomposed

Source: `te/sw/pk20_m1234/cx.sysprog`. Its md5 `a6f762d495f48410b7d0b3febb13382b` equals the joined stage
`FormalRV/Audit/CainXu2026/CainXu2026Kernel.sysprog` per `Resource/System/README.md:29` (I recomputed the md5 of
the scratch file; I did not re-join the stage folder).

### 2.1 By gadget (COMPILED clock; `time_gap_breakdown_pk20_m1234.txt`)

| Part | Seconds | Share |
|---|---|---|
| `unaryQROMSegCohTop` (lookup, depth 10) | 162.6 | 87.0 % |
| `cxUnlookup` | 13.38 | 7.2 % |
| — `powerProductRelease` × 2 | 2 × 3.59 | |
| — `cxPhaseFixup` (contains `powerProduct` × 2 at 2.105) | 6.20 | |
| `qclaRunwayAddC` (in-place CLA, n = 2077) | 10.64 | 5.7 % |
| `copyWindowTo` × 4 | 4 × 0.0586 | 0.1 % |
| **`cxLaAt`** | **186.9** | |

VM (`Resource/System/CainXu2026.vm.json`): `"runtime_upper_bound_ns":186888087444`, `"status":"LOCATION_COUNT_ONLY"`,
`"full_resource_validation":false`, `"allocation_lifetimes":"not_validated_structured"`,
`"mode":"count_only: capacity and budget checks skipped"`.

### 2.2 Lookup, per node

Spans: S(9) = 80.89 s, S(8) = 40.38 s (breakdown). Loop periods in the listing: 135,639,000 ns (node),
64,783,000 ns (leaf).

| Level | Count | Each | Total | Share of lookup |
|---|---|---|---|---|
| leaf (2048-target fan-out as one product measurement) | 1,024 | 64.8 ms | 66.3 s | 40.8 % |
| d = 1 node (derived: S(1) = (80.89 − 255·0.1356)/256 = 180.9 ms) | 512 | ≈ 51.3 ms | 26.3 s | 16.2 % |
| d ≥ 2 node | 510 | 135.6 ms | 69.2 s | 42.5 % |
| root's own (pair flush etc.) | 1 | 162.6 − 2·80.89 = 0.8 s | 0.8 s | 0.5 % |

Mean 158.9 ms per lookup Toffoli, against: 3.2 ms (paper's implied share), 13.3 ms (1 τ_s floor), 26.7 ms (the
paper's own 1 τ_s coupling + 1 τ_s measurement).

### 2.3 Per surgery: rounds × round period

Round loops in the whole listing (`grep -o '< 24 every N ns'` on `cx.sysprog`):

| Period | Loops | What |
|---|---|---|
| 1.010 ms | (18 `every 1010000`) | memory round `surfaceRound` (20 µs 2q layers, 400 µs measure, 100 µs reset; `CainXu2026.machine`) |
| 1.090 ms | 60 | pipelined merged round (cat joint check) |
| 1.162 / 1.202 ms | 4 / 2 | lookup-node variants |
| 1.320 / 1.340 ms | 6 / 29 | non-pipelined merged rounds (`MERGE_IDLE`) |
| 1.520 ms | 11 | fan rounds (adder levels, powerProduct) |

Every surgery is **24 rounds** (LP24, d rounds), so one surgery slot is 26.2–36.5 ms against the paper's
τ_s = 13.33 ms (2d/3 at d = 20, 1 ms). The lookup node member (`unaryQROMSegCoh.sysprog`) holds 7 round loops:
2 × 1.09, 1 × 1.162, 2 × 1.202, 2 × 1.34 ms (unweighted mean 1.20 ms). So a d ≥ 2 node (135.6 ms) is about
4.7 slots of 24 × 1.2 ms, a leaf 2.2 slots. A time-weighted period for the whole kernel was not measured for
this kernel (**UNCONFIRMED**; I use 1.2 ± 0.12 ms below).

### 2.4 Adder

`qclaGLevel.sysprog:4`: each batch step is `240000000*(min(k,1160))/1160 + 66243000 ns`, i.e. the paper-rate
factory wait plus 66.2 ms of surgery (coupling group + readout group), against the paper's 3 τ_s = 40 ms.

| | Seconds |
|---|---|
| factory production waits, 20,668 CCZ × 240/1160 ms | 4.28 |
| surgery steps and Clifford layers (remainder) | 6.36 |
| **adder** | **10.64** |

Paper-model cost of the same in-place CLA: 6.2–7.7 s (§1.2). Ratio 1.4–1.7×. The adder is not where the gap is —
but its parallel layers are exactly where H4 and the 72.6 M-qubit peak come from (§3.4).

### 2.5 Factory, decode, routing

- **Factory wait.** 21,743 CCZ per lookup-addition (`vm.json` `"magic |CCZ>":21743` = 1,023 + 20,668 + 52), charged
  by the compiler as an amortised wait of 240/1160 ms each: 4.50 s = 2.4 % of the kernel. `te/VM_STATUS.md`: "The
  VM has no stock model, so this throughput is not VM-checked." Latency of the request itself is 1 µs
  (`magic_state_latency_ns: 1000`).
- **CCZ count versus the paper's circuit.** GE2019 has ≈ 5,196 Toffolis per lookup-addition; ours has 21,743
  (in-place CLA is ≈ 10n). Total 1.096·10¹⁰ CCZ; at the paper's own factory rate that is 26.3 days of factory
  output at 100 % utilisation, 27 % of the 97 days.
- **Decode / feed-forward waits.** `decoder_latency_ns: 1000000` (1 ms, a uniform constant — our assumption, the
  paper has no reaction time). VM counts: 366,828 `decode_syndrome`, 8,823,786 decoded rounds, peak 6,983
  concurrent decoders. The share of 186.9 s that is decode wait was **not measured for this kernel
  (UNCONFIRMED)**. The only compiled data point is from the oldest kernel: `sw/base` 1,338 s →
  `sw/dec10ms` 1,735 s, i.e. +44 s per extra ms of latency (3.3 % of that kernel at 1 ms).
- **Routing.** `route_latency_ns: 1000` (1 µs). `sw/base` → `sw/route100us`: 1,338 → 1,348 s. Atom transport is
  not in the round period at all (20 µs gate layers).

### 2.6 Unlookup

13.38 s against a GE2019-style measurement-based unlookup of 2·√(2¹⁰) = 64 measurement steps
(≈ 0.85–0.93 s at the paper clock): 14–16×. This is mostly ours (power products executed with full surgeries,
24-round fans at 1.52 ms). It is 7 % of the kernel.

---

## 3. Attribution ladder, paper → ours (per lookup-addition)

Total factor 186.9 / 16.62 = 11.24. Only the two ends and the rows marked COMPILED are measured; every
normalisation in between is arithmetic on the compiled clock.

| # | Step | Seconds | Factor | Owner | Level |
|---|---|---|---|---|---|
| L0 | Paper allowance | 16.62 | — | — | MODEL from PAPER_TEXT |
| L1 | Floor from the paper's cited constructions: serial unary lookup, deferred fix-ups, in-place Draper CLA waiting for its batches | 18.6 (generous) … 32.2 (paper's own 1 τ_s per measurement) | ×1.12 … ×1.94 | AUTHOR | MODEL (§4) |
| L2 | Realistic Pauli-based lookup at the paper's clock: node = coupling + measurement, leaf = one fan-out surgery, 1 ms reaction per feed-forward (waterfall W2) | 51.4 | ×3.09 cumulative | AUTHOR (the lookup is not log-depth; the paper models no reaction time) | MODEL (`te/waterfall.py`, formula re-checked: 3,070 τ_s + 2,046 ms + 0.93 + 2.96 + 4.5) |
| L3 | Surgery rounds 13.33 → 24 on the non-factory part | 88.9 | ×1.8 = ×1.2 (d 20 → 24) × ×1.5 (2d/3 → d) | OPEN — see note A | MODEL |
| L4 | Round period 1.00 → ≈ 1.2 ms | 105.8 | ×1.2 (range 1.09–1.34) | split: ×1.09 AUTHOR (a merged round carries the joint check), remainder OURS (non-pipelined rounds) | MODEL; periods are COMPILED |
| L5 | Remaining executed Cliffords and scheduling after M1–M4 | 186.9 | ×1.77 | OURS | endpoint COMPILED + VM count-only |

Check: 3.09 × (88.9/51.4 = 1.73) × (105.8/88.9 = 1.19) × 1.77 = 11.2. ✔

Read from our side (the ledger's direction), for the pk20 kernel rather than the g33_b one the ledger shows:

| Step | Seconds | × claim |
|---|---|---|
| W0 compiled (pk20_m1234) | 186.9 | 11.24 |
| period → 1.00 ms (p = 1.2 ms; 1.09 → 171.8, 1.34 → 140.6) | 156.5 | 9.4 |
| rounds 24 → 13.33 (p = 1.2; 1.09 → 97.5, 1.34 → 80.1) | 88.9 | 5.3 |
| W2 PBC ideal | 51.4 | 3.09 |
| W3 log-depth lookup granted | 8.68 | 0.52 |

The **OURS residual W1/W2 is now ≈ 1.7 (1.6–1.9)**, down from the ×3.84 printed in `GAP_LEDGER.md:113`. The
ledger's §3 table is stale: it still describes the 462.3 s kernel (`g33_b_waterfall.txt`), while its §2 table
ends at 186.9 s.

**Note A (rounds).** The paper states τ_s ≈ 2d/3 with d = 20 (`main.tex:766`). Its numerical support is one
low-rate gadget on bb18: `main.tex:452` "With $\taus = 15 \approx 2d/3$, the surgery error rates are within an
order of magnitude of the $\bb$ block failure rate at idling ... We expect similar behavior for the larger
gadgets". Nothing is benchmarked for parallel high-rate surgery or for the time-efficient codes, which are from
"upcoming work" (`main.tex:230`, `:758`). We compile on LP24 (d = 24, the memory code) with d rounds. So the
×1.8 is our deviation from an author-stated but unbenchmarked rule, on a substitute code: it cannot be charged to
the author as an omission, nor to us as a defect. If the author's rule were adopted on our code (16 rounds) the
kernel would be about (182.4 × 16/24) + 4.5 ≈ 126 s, 7.6×.

### 3.4 What the 186.9 s presupposes (all three are favourable to the paper)

1. **H4, parallel PPMs inside one high-rate block.** `main.tex:766` "Assuming each layer of parallel two-body PPMs
   can be implemented in parallel using, e.g. high-rate surgery". Our lowering runs per-PPM check ladders
   concurrently; the VM's capacity-checking mode refuses this (`LOOP_BORROW_OVERLAP`, `te/VM_STATUS.md` §2).
   With H4 withheld (`sw/g35_bser`, an older compile, A + B only): lookup 434.5 → 434.5, unlookup 15.0 → 361.7,
   adder 12.5 → 5,994 s; kernel 462.3 → 6,792 s (×14.7; 409× the claim). COMPILED, upper bound. Not re-run on the
   pk20 kernel.
2. **An unbounded machine.** `CainXu2026.machine`: qubits, decoders, max_parallel_gates = 10¹². VM count-only
   demands: peak 72,582,860 physical qubits, 38,294,070 parallel gates, 6,983 decoders — about 700× the 102k
   atoms. The time is therefore at unlimited space.
3. **A uniform 1 ms reaction and 1 µs routing**, which the paper does not state and the project rules forbid
   treating as given.

The lookup (87 % of the time) does not use parallel trips (its time is unchanged when H4 is withheld), so the
serial-lookup part of the gap does not rest on H4. Its qubit peak in isolation was not measured (UNCONFIRMED).

---

## 4. The compiler-independent floor, re-derived

Inputs (all from the paper or the papers it cites): τ_s = 13.33 ms; a lone Toffoli ≥ 1 τ_s even with fix-ups
deferred (`main.tex:768`); a mid-circuit measurement = 1 PPM = 1 τ_s (`main.tex:583`, `:680`); factory 1,160 CCZ
per 240 ms, one batch at a time (`main.tex:770` "As soon as the produced $\ccz$ states are fully consumed, another
batch is produced"); unary lookup = 2^{q_a} Toffolis and 2^{q_a} measurements (`main.tex:676`); space holds the
original compilation plus n − 2 log n (`main.tex:774`), hence one lookup word register and no log-depth-lookup
workspace.

| Term | In-place Draper (20,342 Toffolis) | Out-of-place count (10,203) |
|---|---|---|
| lookup, 1,023 sequential couplings × 1 τ_s | 13.64 s | 13.64 s |
| lookup measurements, 1,023 × 1 τ_s (paper's own accounting) | +13.64 s | +13.64 s |
| unlookup, 64 × 1 τ_s | 0.85 s | 0.85 s |
| adder: (⌈T/1160⌉ − 1) batches × 240 ms | 4.08 s | 1.92 s |
| adder layers at the paper's own 3 τ_s (not in `paper_floor.py`) | +1.76 s | +0.88 s |
| **generous floor** (measurements overlapped) | 18.57 s = **1.12×** (108 d) | 16.41 s = 0.99× (96 d) |
| generous + adder layers | 20.33 s = 1.22× | 17.29 s = 1.04× |
| **paper's-own-accounting floor** | 32.21 s = **1.94×** (188 d) | 30.05 s = 1.81× |
| + adder layers | 33.97 s = 2.04× | 30.93 s = 1.86× |

`te/paper_floor.py` prints 18.573 s / 108.4 d / 1.12× and 32.213 s / 188.0 d / 1.94×; my independent numbers agree.

Verdict:

- **Under the paper's own lookup accounting the claim is below the floor by ≈ 1.9–2.0×**, independent of our
  compiler. The lookups alone (27.3 s) exceed the whole 16.62 s allowance (1.64×).
- **The "most generous" 1.12× is not robust.** It needs the in-place adder's Toffoli count. That is the right
  count — the accumulation is in place, and the paper's "≈ 4 log(n)" depth (`main.tex:760`) is Draper's in-place
  depth (`log-adder.tex:464-466`: "The depth is $4 \log n + O(1)$") — but the paper's ancilla figure
  "n − 2 log(n)" (`main.tex:774`) is Draper's out-of-place one (`log-adder.tex:460-461`: "$n - w(n) -
  \floor{\log n}$ ancillae. The depth is $2 \log n + O(1)$"; in-place needs 2n − 2 − w(n−1) − ⌊lg(n−1)⌋ = 4,073).
  With the out-of-place Toffoli count the generous floor is 0.99–1.04×, i.e. within rounding of the claim.
  So: sure gap ≥ 1.8×–2.0× under the paper's measurement accounting; ≈ 1.0–1.2× if every measurement is granted
  free overlap. The paper mixes in-place depth with out-of-place space (AUTHOR, also a space gap of 2,047 logical
  qubits, `GAP_LEDGER.md:136`).
- The floor contains no Clifford cost, no reaction time, no coset preparation and no QFT.

---

## 5. What is not in the kernel

| Part | Status | Time | Level |
|---|---|---|---|
| Modular exponentiation | kernel × 504,192; the whole-program `.qec`/`.sysprog` do not exist in the working tree (`Resource/System/README.md:104-106`: "deleted in the working tree ... last built 2026-09-05 and 2026-08-25. They predate the current `CainXu2026.qppm`") | 1,090.6 d | MODEL on a COMPILED kernel |
| Coset preparation, 2 calls | compiled once, with the older compiler cx33 (A + B, before M1–M4, F1/F2): `te/sw/cp33_b/end.txt` 27.91 d each; 34.5 d (A only), 44.9 d (neither) | 55.8 d | COMPILED (older fork); not VM-replayed as far as I could find (UNCONFIRMED) |
| IQFT / readout | not compiled. `GAP_LEDGER.md:129`: "about 20 d, estimated, windowed form; not compiled"; an earlier compile at widest-trip pitch read 2.67·10⁵ d | ≈ 20 d | MODEL, low confidence |
| Whole program | never composed at the system layer | ≈ 1,166 d ≈ 12.0× | MODEL |

Coset preparation is **ours**, not the paper's: `CainXu2026.prog/cosetPrepFromZero.prog` calls
`mulFromLowConst`, which is `mulAccConstLow` (cm = 29 controlled additions) + a swap + `mulAccConst` over all
`bits` = 2,077 positions, each a Cuccaro ripple addition of 1,144 s (`cp33_b/end.txt`: `ctrlAddConst: span 1144 s
(x2077 in program)`). 2 × 2,106 ripple additions at 1,144 s is where the 55.8 d come from. GE2019 treats the
coset initialisation as negligible (`Library/1905.09749/source/main.tex:1007`), and the Cain–Xu paper does not
mention it. A CLA-based or O(cm)-addition preparation would be minutes to about a day (my estimate, not built).

The paper's 97 days is derived from the total Toffoli count of GE2019, so it nominally covers the whole
algorithm; comparing our modexp-only 1,091 d to it is slightly favourable to us (add ≈ 7 % for the rest).

---

## 6. Standing of the stages: a scratch fork

- `Resource/System/README.md:36-37`: "**The compilers are not the canonical ones.** These stages come from the
  scratch fork `compiler/_scratch/pbc/tree`, the canonical compiler plus the patch series in its `PATCHES.md`."
  Binaries `prepqec_pbc17.exe`, `qecsys_pbc20.exe`; VM `vm_bigint/v45mem13_big.exe` (a VM fork, patches 1–13).
- I grepped the canonical `compiler/lib` and `compiler/bin` for the flags used: `FORMALRV_PAR_IDLE_HOIST`,
  `FORMALRV_FAN_TWO_FAMILIES`, `FORMALRV_CCZ_STATE_GROUPS`, `FORMALRV_PATCH_FOLD`,
  `FORMALRV_EXCLUSIVE_RECORD_ARMS` → 0 files each in the canonical tree, present only in the fork.
  (`FAN_PRODUCT`, `CCZ_TWIST`, `QEC_BATCH`, `PLUS_FOLD_ROUNDS`, `MERGE_IDLE` do exist in the canonical tree.)
- `PATCHES.md` lists two manual fixes "not captured by their scripts", so the fork is not reproducible from the
  patch scripts alone.
- The `.qppm` passes M1–M4 are Python rewriters in `compiler/_scratch/qopt`, validated by simulation
  (`te/check_m1234_lookup.py`: 24/24 random runs, 10 mutants fail), not by a Lean proof. The kernel `.qppm` uses
  syntax (`f[...]`, `p[...]`, `prepare |CCZ>`) the canonical language does not have.
- No Lean statement connects `CainXu2026Kernel.*` to `CainXu2026.prog`/`.qppm`; the PROVED CainXu results
  (`cx_top_semantic`, `PaperPointRequires`) are about the program-level `.prog`/`.qppm`, not about this kernel.
- VM: count-only (`"full_resource_validation":false`). In capacity-checking mode the listing's parallel loops are
  refused (H4).
- The compiled history contains invalid intermediate rows that were later withdrawn (415.4 s, 545.5 s, 444.4 s:
  `GAP_LEDGER.md:89-98`) and fork defects found only by measurement (3,758 d, 309.6 s per leaf:
  `CLIFFORD_FRAME_PBC.md` §16i). The current row has had no independent re-derivation.

Consequence: "186.9 s / 11.2×" is the best available **scratch** measurement — COMPILED by an unverified fork,
VM-consistent on the clock only. It should be reported as provisional, with the direction of each caveat stated:
H4 and the unbounded machine make it too small; the 24-round surgery, the ≈ 1.2 ms round and the ×1.7 residual
make it too large relative to what the paper's stated rules would give.

---

## 7. Open items I could not confirm

1. The exact arithmetic behind "97 days" (baseline and speedup are not printed in the paper).
2. The decode-wait and routing share of the pk20 kernel (only the oldest kernel has sensitivity compiles).
3. A time-weighted round period for the pk20 kernel (I used the node's seven loops: 1.2 ± 0.12 ms).
4. Whether H4-withheld on the pk20 kernel still gives ≈ ×14.7 (only measured on g33_b).
5. Whether the coset-preparation and IQFT numbers survive the current fork (cp33 is from cx33; IQFT never compiled).
6. `breakdown.py` was run with `te/rsa2048_zr.inputs`, whose layout bases differ from
   `Resource/System/CainXu2026.inputs` (accBase, addBase, expWire, recBase, ctrlWire); the program span printed is
   186.9 s either way per the VM json, but I did not re-run with the committed inputs.
