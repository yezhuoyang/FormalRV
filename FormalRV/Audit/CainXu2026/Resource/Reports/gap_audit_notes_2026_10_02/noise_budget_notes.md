# noise_budget: logical-error and success-probability audit of Cain, Xu et al. 2026 (arXiv 2603.28627)

Reader dimension: `noise_budget`. Read-only audit; nothing was built or replayed. All arithmetic is in
`noise_budget_calc.py` (output `noise_budget_calc.out`) beside this file.
Paper = `Library/2603.28627/source/main.tex` (line numbers below), figures `figure_2.pdf`, `figure_3.pdf`, `figure_4.pdf`.

Evidence tags: PROVED (Lean, as recorded in repo docs; I did not rebuild) / COMPILED / VM (count-only: capacities NOT checked) /
MODEL (my arithmetic from stated numbers) / PAPER_TEXT / UNCONFIRMED.

## 1. What the paper states

| Item | Paper statement | Where |
|---|---|---|
| Noise model | Circuit-level depolarizing, one parameter p; channels only after CNOT, after prep, before measurement. No idle channel, no loss, no leakage | l.526-530 "Each CNOT gate is followed by a two-qubit depolarizing channel with error rate $p$" |
| Memory experiment | d/2 cycles simulated; block error = any logical observable fails | l.539 "consisting of $d/2$ stabilizer measurement cycles"; l.554 |
| Decoder | BP + localized statistics, ensemble of 5 instances per syndrome | l.547, l.551 |
| lp24 [[5278,1480,<=24]] | "extrapolated per-cycle block failure rates ... of ≈ 10^-11" at p=0.1% | l.192; l.370 "≲ 10^{-11}" |
| lp20 [[4350,1224,<=20]] | "≲ 10^{-10} at p=0.1%" | l.354 |
| lp16 [[2610,744,<=16]] | "≈ 10^{-7} at p=0.1%" | l.338 |
| processor lp20^{3,5} [[1122,148,<=20]] | "≲ 10^{-11}" at p=0.1%, fit y=a x^10, "a = 18.5" | l.323, l.403 |
| bb18 [[248,10,<=18]] | "≲ 10^{-11} at p=0.1%" | l.381 |
| How the rates are obtained | "Least-squares power law fits (dashed lines) are used to extrapolate to lower physical error rates $p$ which could not be numerically simulated"; for lp20/lp24 "we therefore fit the form $y=ax^{d/2}$ from the smallest physical error rate" | l.185 |
| Distances | Only upper bounds ("≤"), from decoder-based estimation; LP bound d ≤ min((r_A+1)!,(n_A+1)!) = 24 for 3x7 and 3x5 seeds | l.301-307, l.55-59 |
| Surgery error | "within an order of magnitude of the processor and factory code"; "Therefore, we take the memory zone error rate as an approximation for the total architecture error rate." | l.209 |
| Surgery simulation | One gadget (A_p on bb18), tau_s=15, p ≥ 0.4% only | l.403, l.452, figure_4.pdf b |
| Surgery length | 2d/3 cycles "chosen to minimize the total logical error rate" | l.211, l.489 |
| T state | d_s=7 surface code "logical error rate ≲ 10^{-6}"; cultivation p_T ≈ 10^-6 at p=0.1% (cited), "fewer than two total attempts" | l.518 |
| CCZ | "p^L_CCZ ≈ 28(2 p_T)^2"; "each with an error rate p^L_CCZ ≈ 10^{-10}"; factory Clifford noise "can be neglected to good approximation" | l.511, l.513, l.520 |
| Total budget | Fig. 3a only: "n_Toff = log(0.9)/[τ_Toff log(1−P_L)], where τ_Toff = 19·2d/3, and P_L is the extrapolated block error rate per cycle of the memory code", balanced architecture | l.224, l.218 |
| p needed | "ECC-256 requires p=0.093% with the lp24 memory (compilation (1) can also be implemented with p=0.070% using the smaller lp20 memory), whereas RSA-2048 and DH-2048 require slightly reduced physical error rates." | l.224; figure_3.pdf legend: lp24 p=0.065/0.075/0.093%, lp20 p=0.048/0.055/0.070% |
| Cycle time | "assuming 1 ms per cycle" | l.226 |
| Atom loss | Only as upside: ">50% of errors due to heralded atom loss ... could effectively lower p by a factor of two" | l.192, l.518 |
| Shots / repetitions | Not mentioned anywhere | grep: no "shots", "repetition", "retry" |
| Time-efficient (97 d, 102,000 qubits, P=1160) | No error rate, no success probability; codes are "upcoming work"; "d is taken to be 20"; Toffoli count 5.3e9 appears only in figure_3.pdf b | l.230, l.758, l.766; figure_3.pdf |

Note on the printed fit constants: "a = 14.6" (lp16, b=7.1) and "a = 18.5" (lp20^{3,5}) reproduce the stated rates only if read as
log10 of the prefactor: 10^14.6·(1e-3)^7.1 = 2.0e-7 and 10^18.5·(1e-3)^10 = 3.2e-12. Read literally (y = 18.5·p^10) they give 1.9e-29.
This is a presentation slip, not a resource gap (MODEL).

## 2. Reproduction of the paper's own budget (MODEL, their numbers only)

Fits used: lp24 P_L = 1e-11·(p/0.1%)^12, lp20 P_L = 1e-10·(p/0.1%)^10. Formula of l.224 with τ = 19·40/3 = 253.3 cycles:

| Code, p | P_L/cycle | n_Toff at 90% | Matches Fig. 3a box |
|---|---|---|---|
| lp24 0.093% | 4.2e-12 | 9.9e7 | ECC-256 (1) 9.0e7: yes |
| lp24 0.075% | 3.2e-13 | 1.3e9 | RSA-1024: yes |
| lp24 0.065% | 5.7e-14 | 7.3e9 | RSA-2048 6.5e9: yes |
| lp20 0.070% | 2.8e-12 | 1.5e8 | ECC (1): yes |
| lp20 0.048% | 6.5e-14 | 6.4e9 | DH-2048: yes |
| lp24 0.100% | 1e-11 | 4.2e7 | below every benchmark |
| lp20 0.100% | 1e-10 | 4.2e6 | below every benchmark |

The formula and the fits are reproduced. Consequence: **at p = 0.1% (the rate at which every block error rate, the CCZ rate and
the cultivation rate are quoted) no benchmark in Fig. 3a meets the paper's own 90% budget.**

Per configuration at p = 0.1%, memory block only (the only term the paper budgets):

| Configuration | Cycles | Days @1 ms | E[memory failures] | Success | p needed for 90% |
|---|---|---|---|---|---|
| RSA-2048 balanced (6.5e9 Toff, 10 τ_s, lp24) | 8.67e11 | 1.0e4 (matches l.80) | 8.7 | 1.7e-4 | 0.069% |
| RSA-2048 space-efficient (43 τ_s, lp24) | 3.73e12 | 4.3e4 (matches figure) | 37 | 6.5e-17 | 0.061% |
| ECC-256 (1) balanced (9.0e7, 19 τ_s, lp20) | 2.28e10 | 264 (matches l.83) | 2.3 | 0.10 | 0.074% |
| ECC-256 (1) space-efficient (72 τ_s, lp20) | 8.64e10 | 1.0e3 | 8.6 | 1.8e-4 | 0.064% |
| ECC-256 (2) balanced (7.0e7, lp24) | 1.77e10 | 205 | 0.18 | 0.84 | 0.096% |

The 90% boxes are stated "in the balanced architecture" (l.218). The space-efficient ("as few as 10,000 qubits") runs are 3.8-4.3x
longer and get no budget of their own: they need p ≈ 0.061-0.064%.

## 3. Terms the 90% budget leaves out (paper's own rates, RSA-2048 balanced, p = 0.1%; MODEL)

| Term | Expected failures | Paper basis |
|---|---|---|
| memory lp24 (budgeted) | 8.7 | l.224 |
| processor lp20^{3,5} idle, ≲1e-11/cycle | 8.7 | l.323 |
| processor under surgery every cycle, "within an order of magnitude" → up to 1e-10/cycle | up to 87 | l.209, l.452; figure_4.pdf b shows surgery ≈ 8-15x idle on bb18 at p = 0.4-0.7% |
| 5 bb18 factory blocks, ≲1e-11 each | up to 43 | l.381, l.626 |
| CCZ states, 6.5e9 × 1e-10 | 0.65 (success ≤ 0.52 from this alone) | l.520 |
| merge-readout (timelike) error q | not given | none |

- l.209 argues surgery is "within an order of magnitude" and then sets total = memory. Its own statement permits a 10x larger
  per-cycle rate on the processor, which is under surgery in every cycle of the serial schedule. The budget is optimistic
  by up to ~10x in rate; compensating needs a further 10^(-1/12) = 0.83x in p (lp24).
- The CCZ term: 6.5e9 × 1e-10 = 0.65 breaks a 90% target for RSA-2048 on its own.
  A 0.05 share needs p_CCZ ≤ 7.7e-12, i.e. p_T ≤ 2.6e-7 (the paper's cultivation point is 1e-6). For ECC-256 the term is 0.009: fine.
  The paper gives no p_T(p) formula (cited to Sahay et al.), so the CCZ sensitivity to p cannot be derived from the paper.
- Gidney 2025's 6.5e9 is "expected Toffolis per factoring (not per shot)" with E(shots) = 9.2
  (`Library/2505.15917/source/main.tex` l.1124-1125 and the logical-cost table). The paper treats it as one run with one 90% budget.
  Per shot the memory term at p=0.1% is 0.94 (39% per-shot survival), CCZ 0.07. This softens the RSA numbers above, but then shot
  retries (Gidney l.1217-1219 divides his time by the no-error probability) multiply the 1.0e4 days, which the paper does not do.
  Either reading leaves an unaccounted factor: one-run reading → p ≤ 0.069%; per-shot reading at 0.1% → runtime ÷ (0.39·0.93) ≈ ×2.7.

## 4. Time-efficient RSA-2048 (the 97-day / 102,000-qubit claim our audit compiles against)

The paper states no error rate for its processor/factory codes and no success probability (l.755: "Our goal is not to specify
concrete circuits or instruction sets"). Using the nearest stated numbers (MODEL, 97 d = 8.38e9 cycles):

| Assumption | Block-equivalents | E[failures] |
|---|---|---|
| CCZ, 5.3e9 × 1e-10 | n/a | 0.53 (success ≤ 0.59) |
| 6,144 logical at lp24 density/rate (1e-11) | 4.2 | 0.35 |
| + 2,026 CLA ancilla logical (l.774 "n − 2 log n") | 5.5 | 0.46 |
| same data at the "d = 20" (l.766) rate 1e-10, lp20 density | 5.0 | 4.2 |
| all 102,000 qubits as lp24 footprints (7,177 q) at 1e-11 | 14.2 | 1.2 |
| all 102,000 qubits at d=20 rate 1e-10 | 17.3 | 14.5 |

Even on the paper's schedule the claim has no stated budget, and by its own nearest numbers no 90% budget at p = 0.1%:
best case exp(−0.53−0.35) ≈ 0.41, whole-machine exp(−1.7) ≈ 0.18, and at the d = 20 the appendix names, < 1%.

**Correction to our own prior scratch claim** (`te/GAP_LEDGER.md` §6c, `docs/design/LOGICAL_NOISE_LOCATIONS.md` l.164-166):
"the 16 data blocks at the paper's P_L give 1.3 expected block failures at the paper's 97 days" multiplies OUR block count
(16 LP24 blocks = 23,680 logical; 23 blocks in pk20_m1234) by the PAPER's time. The paper's own logical footprint is
6,144(+2,026), i.e. 4.2-5.5 lp24-size blocks → 0.35-0.46. The 1.3 should not be attributed to the author as stated; about 1.2 is
reached only by charging the whole 102,000-qubit machine at the lp24 rate.

## 5. Our compiled schedule (VM count-only) against the budget

Source: `FormalRV/Audit/CainXu2026/Resource/System/CainXu2026.vm.json` (status `LOCATION_COUNT_ONLY`, mode
"count_only: capacity and budget checks skipped", machine with 1e12 qubits/decoders: capacities NOT checked). Kernel = one
lookup-addition, ×504,192 (README there). Round 1.01 ms (`te/sw/pk20_m1234/end.txt`: surfaceRound span 0.00101 s). Block = 5,278 data qubits.

| Quantity | Per kernel | × 504,192 |
|---|---|---|
| runtime | 186.888 s | 1,090.6 d = 11.24 × 97 d |
| qubit_ns_block_allocations | 1.2619e17 | V = 1.19e13 carrier-rounds (upper bound) |
| qubit_ns_all | 1.5596e17 | V_all = 1.48e13 |
| data register (121,394 q = 23.0 blocks, whole run) | n/a | V_data = 2.15e12 |
| decode_syndrome (merge readouts) | 366,828 | M = 1.85e11 |
| magic CCZ | 21,743 | Q = 1.096e10 |
| decoded rounds | 8,823,786 | 4.45e12 |
| average live qubits | 834,500 (158 block-equivalents) | peak bound 72.6 M |

At the paper's rates (lp24 1e-11; CCZ 1e-10): L ≈ 119 + 1.10 (+ M·q, q not given by the paper), so nothing is certifiable.
Data register alone: 21.5. Break-even rates:

| Target | ε per block-round | q per merge readout | μ_CCZ | p giving that ε on the lp24 fit |
|---|---|---|---|---|
| L ≤ 0.1 per term | 8.4e-15 | 5.4e-13 | 9.1e-12 | 0.055% (data register only: 0.064%) |
| L ≤ 0.01 per term | 8.4e-16 | 5.4e-14 | 9.1e-13 | 0.046% (data only: 0.053%) |

Attribution of the 119 (against the paper-machine equivalent 14.2 blocks × 8.38e9 cycles × 1e-11 = 1.19, ratio 100):
- ×11.2 runtime (split between author and ours in the runtime ledger; other dimensions).
- ×~11 average live space (158 vs 14.2 block-equivalents): OURS/OPEN. Our schedule holds far more concurrent ancilla blocks
  than the paper's 102,000-qubit machine; count-only mode does not check that this fits.
- Our Q = 1.096e10 CCZ is 2.07× the paper's 5.3e9 (figure_3.pdf). The paper does not derive 5.3e9 in its text; our count is the
  VM's all-taken upper bound. OPEN.
- These numbers supersede the g33_b figures in LOGICAL_NOISE_LOCATIONS.md §5b (V = 1.9e13, M = 8.0e11, L ≈ 192 at 2,711 d):
  the newer kernel lowers V by 1.6x and M by 4.3x; Q is unchanged. That doc has not been updated.

## 6. What the repo proves

| Statement | Where | Level |
|---|---|---|
| `chain_close`, `located_close`, `stochastic_within`, `event_close_half`, `chan_mix`, `success_close`: located noise with per-location failure ε_t moves any event probability by ≤ Σ ε_t; no independence assumed | `FormalRV/Descent/Passes/LocationNoise.lean` (l.53, 86, 99, 134, 151, 190; no `sorry`/`axiom` in grep); doc says built 2026-09-29, 6 accepts | PROVED (general theorem; not re-built by me) |
| PPM-layer row with `(1+pL)^N_L (1+pT)^N_T − 1`, rates as symbols pL, pT; CainXu artifact meets it (`noise_rates`, `noise_tables`, `noise_program`, `noise_fresh`) | `FormalRV/Audit/CainXu2026/Semantic/Compilation/PrintedSpec.lean` l.205-227, 259-307; `Descent/Passes/LogicalNoise.lean` `NoisyAs.close` | PROVED, but vacuous at realistic rates (N_T = 7.69e10 at 7 T per Toffoli; every instruction charged for the whole machine). Our methodology, not the paper's |
| Algorithmic success ≥ 0.933 at cm=29 (0.99195 at cm=38), synthesis E ≈ 1.8e-4 | GAP_LEDGER §6b (`Semantic/Validation/PaperPointRequires.lean`) | PROVED per ledger (not re-checked) |
| Counts V, M, Q | VM count-only JSON | VM (count-only), upper bounds |
| L = V ε + M q + Q μ at CainXu | `compiler/_scratch/noise_loc/location_bound.py` + `cainxu_paper_rates.json` | MODEL. The theorem is not instantiated in Lean on the CainXu schedule, and assumption A3 (ideal .qec/.sysprog semantics) is not proved |
| Rates ε, q, μ | Named hypotheses only | hypotheses |

## 7. Sensitivity

Formulae the paper gives: block rate y = a·p^(d/2) (lp20, lp24, lp20^{3,5}) and a·p^7.1 (lp16); p_CCZ = 28(2p_T)^2; the 90% formula.
Formulae the paper does NOT give: P_L as a function of d within a family, p_T(p), surgery error vs p below 0.4%, any cycle-time or
idle dependence, any loss model.

### 7a. Physical error rate p (lp24 fit, exponent 12)

| p | P_L lp24 | P_L lp20 | RSA balanced E[fail] | 97 d × 14.2 blocks | Our schedule V·ε |
|---|---|---|---|---|---|
| 0.20% | 4.1e-8 | 1.0e-7 | 3.6e4 | 4.9e3 | 4.9e5 |
| 0.15% | 1.3e-9 | 5.8e-9 | 1.1e3 | 154 | 1.6e4 |
| 0.10% | 1e-11 | 1e-10 | 8.7 | 1.2 | 119 |
| 0.093% | 4.2e-12 | 4.8e-11 | 3.6 | 0.50 | 50 |
| 0.075% | 3.2e-13 | 5.6e-12 | 0.28 | 0.038 | 3.8 |
| 0.065% | 5.7e-14 | 1.4e-12 | 0.049 | 0.0068 | 0.68 |
| 0.050% | 2.4e-15 | 9.8e-14 | 0.0021 | 2.9e-4 | 0.029 |

A factor 2 in p is a factor 4,096 in the memory term. 0.1% fails every benchmark, 0.065% passes RSA-2048 balanced; our
11.2x-longer, ~11x-wider schedule passes (memory term ≤ 0.1) only at p ≤ 0.055%.

### 7b. Runtime / spacetime factor f at fixed code

The memory term scales linearly with f; the compensating factor in p is f^(−1/12) (lp24) or f^(−1/10) (lp20):
f = 2 → 0.944; f = 11.2 → 0.818; f = 27.8 → 0.758; f = 100 (our V vs the paper-machine equivalent) → 0.681.

### 7c. Code distance if the runtime is 11x longer

No formula in the paper. Its only data: at p = 0.1%, lp16 → lp20 gains ~1000x and lp20 → lp24 gains ~10x. On the latter, an 11x
longer run needs about one more family step (d ≈ 28). The 3x7 (and 3x5) seed family cannot provide it: l.303 bounds
d ≤ min(4!, 8!) = 24, so lp24 is already at the family's ceiling; a larger seed raises the stabilizer weight (r_A + n_A, l.301)
and is not constructed. The alternative within the paper is p × 0.82.

### 7d. Fragility of the extrapolation itself (figure_2.pdf a)

lp20/lp24 have simulated points only for p ≳ 0.25%; the lowest lp24 block rate is ~6e-7 with an error bar ~2e-7..1.5e-6 (read off
the figure, ±30%). The 1e-11 is 5 orders of magnitude below any simulated point, from ONE point, with the slope fixed to d/2
where d is only an upper bound:

| Assumed effective d | Anchor 2e-7 | 6e-7 | 1.5e-6 |
|---|---|---|---|
| 24 | 3.4e-12 | 1.0e-11 | 2.5e-11 |
| 22 | 8.4e-12 | 2.5e-11 | 6.3e-11 |
| 20 | 2.1e-11 | 6.3e-11 | 1.6e-10 |
| 16 | 1.3e-10 | 3.9e-10 | 9.8e-10 |

P_L(0.1%) is uncertain by about 2 orders of magnitude (3e-12 to 4e-10 or more) within the paper's own data; lp16's measured slope
(7.1) is below its d/2 = 8. The memory experiment is d/2 cycles long and has no idle noise.

### 7e. Cycle time

The noise model has no time-dependent channel, so P_L per cycle does not depend on the 1 ms cycle; the budget depends only on the
number of cycles. Shortening the cycle changes days, not success; any real idle/dephasing/loss per ms is outside the model
(l.626 itself notes batching stabilizer measurement "increasing idling times"). No formula given.

### 7f. Magic-state error

| p_T | p_CCZ = 28(2p_T)^2 | RSA balanced 6.5e9 | TE 5.3e9 | Ours 1.096e10 | ECC 9e7 |
|---|---|---|---|---|---|
| 3e-7 | 1.0e-11 | 0.066 | 0.053 | 0.11 | 9e-4 |
| 1e-6 (paper) | 1.1e-10 | 0.73 | 0.59 | 1.23 | 0.010 |
| 3e-6 | 1.0e-9 | 6.6 | 5.3 | 11 | 0.091 |
| 1e-5 | 1.1e-8 | 73 | 59 | 123 | 1.0 |

Quadratic in p_T. RSA-2048 needs p_T ≲ 2.6e-7 (about 4x better than the paper's cultivation point) for a 0.05 share; ECC-256
tolerates p_T up to ~3e-6. The factory's own surgery noise (d_s = 7 patches at ≲1e-6, 2d_s/3 cycles) is folded into "≈ 2 p_T"
without a simulation (l.513).

## 8. Not confirmed

- Anchor values in figure_2/figure_4 are read off plots.
- Whether 5.3e9 Toffolis (figure_3.pdf b) already includes the carry-lookahead overhead: no derivation found in the text.
- The paper's time-efficient codes have no parameters, so every 97-day noise number in §4 borrows lp24/lp20 rates.
- Lean builds were not re-run; PROVED status is taken from repo docs and declaration greps.
