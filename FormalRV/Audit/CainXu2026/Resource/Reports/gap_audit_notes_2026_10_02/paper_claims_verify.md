# paper_claims_verify: adversarial check of the paper_claims reader

Scope: I re-read `Library/2603.28627/source/main.tex` (all 791 lines), rendered `figure_2.pdf`, `figure_3.pdf`, `figure_4.pdf` to PNG and read them, re-ran `paper_claims_rederive.py`, and checked the two cited source papers (`Library/2505.15917`, `Library/1905.09749`). Nothing here is compiled, VM-checked or proved; every number is paper text or MODEL arithmetic. My script: `paper_claims_verify_calc.py` (same scratchpad).

Overall: the reader's quotes and arithmetic are accurate. Four findings need correction (PC-02, PC-06, PC-13, PC-17) and three need a smaller fix (PC-10, PC-11, PC-18). No finding blames the author for a defect of ours, because the reader used no repo artifact.

## Verdict table

| id | verdict | what I checked | correction |
|---|---|---|---|
| PC-01 | CONFIRMED | re-ran script; L270, L466-481, L612-618, L626 | Small addition: an LP code has r_A·n_A·l checks per basis (lp24 1,911; lp20 1,575; lpproc 495; bb18 124), more than floor((n-k)/2) (1,899; 1,563; 487; 119), because some checks are redundant. If every check is measured, the footprint is about 45 atoms higher. The paper says "approximated by". |
| PC-02 | CORRECTED | L141, L164, L171, L179, L224, fig 3 | The fact is right (9,739 is lp20, at most 1,224 logical qubits, so not RSA-2048). The attribution is too strong. The abstract says "Shor's algorithm ... at cryptographically relevant scales", not RSA; L164 says "For the RSA-2048 factoring problem, constructions using 11,000 to 14,000 qubits". It is a framing remark, not a mis-statement. |
| PC-03 | CONFIRMED | script; fig 3b/3c bars read 4.3e4, 1.0e4, 1.0e3, 2.6e2 days | d = 20 is stated at L520 ("6 d_p ... for d_p = 20") and L766 ("d is taken to be 20"). |
| PC-04 | CONFIRMED | L721-725, L739 | 0.5·25 + 0.5·71 = 48. Either the sum or the printed 25 is the typo; the balanced line uses the uncontrolled-adder rate (13), so 25 is the consistent input and 48 the consistent result. |
| PC-05 | CONFIRMED | L211, L279, L403, L452, L489 | "τ_s = 15 ≈ 2d/3" for bb18 (2·18/3 = 12) is in the text at L452. |
| PC-06 | CORRECTED | L224; fig 3a rendered; Gidney 2025 L1124-1125 | See below. The paper discloses the reduced error rate in the fig 3a legend (lp24 at p = 0.065%, 0.075%, 0.093%); the RSA-2048 dot sits inside the 0.065% box. And 6.5e9 is expected Toffolis per factoring including the 9.2 shots, so the per-shot numbers are the physically relevant ones. |
| PC-07 | CONFIRMED | L198, L209, L513, L520 | 28·(2e-6)² = 1.12e-10; ×6.5e9 = 0.73. Caveat: this is at p = 0.1%; at the 0.065% the paper needs for RSA, p_T is lower by an unstated amount. Per shot it is 0.079. Gidney 2025 (L1190-1191) budgets below 1e-12 per CCZ, about 100 times lower. |
| PC-08 | CONFIRMED | L689-699 | ceil(33/7) = 5; exact formula gives 61.1 (k_p-1, 4 copies) or 76.4 (k_p-3, 5 copies) τ_s per original Toffoli against the quoted 71. L689 is in the balanced paragraph; the space-efficient statement is L691. |
| PC-09 | CONFIRMED | grep for reaction, latency, decod, real-time, classical | The paper does acknowledge "increased overhead in classical processing and control" (L448) and "classical overhead" (L491) in words; no time is charged. |
| PC-10 | CORRECTED | L175, L177, L534 | Quotes right. The 1 ms cycle is a disclosed assumption. The 4 ms figure is the reader's own estimate: the 200 µs is today's idle between gate pulses, quoted in a laser-duty-cycle argument, not a design value; and the 20-layer schedule is described as chosen "primarily for ease of simulation". Layer counts are 20 (lp 3x7), 16 (lp 3x5), 12 (bb18), more during surgery (merged degree up to 12). |
| PC-11 | CORRECTED | L448, L450, L454, L515, table | Quotes right. Operation-zone share is 8.4-15.7% (reader wrote 8-14%; paper says 10-20%). Bridges are quantifiable from the paper: "as few as d qubits and d-1 checks" (L441), so two bridges are about 80 atoms, under 1%. The sum |A_m|+|A_p|+|A_f| is slightly generous, since one PPM touches the processor and only one of memory or factory. |
| PC-12 | CONFIRMED | L452, table, fig 4b | Fig 4b shows the bb18 surgery rate is about 9x (p = 0.4%) to 15x (p = 0.5%) the idle rate, and is simulated only for p ≥ 0.4%. The factory gadget is not simulated either. The ≤ 22 merged distance is above the processor distance (20 or 18) that sets τ_s. |
| PC-13 | CORRECTED | L213, L536, L626 | Not a contradiction. The noise model has no idle errors, so deferring the X-ancilla measurement is equivalent to measuring and reusing the ancilla; the paper says it assumes sequential measurement and that the schedule is for ease of simulation. +28% is a sensitivity bound, not an author error. The real unpriced cost is a second readout-and-reset inside each 1 ms cycle, plus idle error during it. |
| PC-14 | CONFIRMED | L185, L307, L526-531, fig 2a | lp24 has data only above about p = 0.25%; the fit is anchored on one point. 1.1^12 = 3.14. Also the memory experiment runs only d/2 cycles in the X basis (L539). |
| PC-15 | CONFIRMED (stays OPEN) | Gidney 2025 L1050-1066, L1166 | Added evidence: loop1 (the only Θ(n³) loop) does 1 lookup on w1 = 6 address bits (64 Toffolis) and 1 addition on l + len m = 32 bits per iteration, a 2:1 lookup:adder ratio. My rough tally over all loops (guessing about 21k primes) gives about 53% lookups, 47% adders, so 50/50 is plausible. Unverified. |
| PC-16 | CONFIRMED | L751-780, script | "Not derivable" stands. The reader's own model gives inconsistent implied baselines (11,381 vs 14,452 days), and its P = 1,160 total exceeds 102,000 before any operation zone. Reader used 6,189 logical qubits where fig 3b says ≈6,144; this changes little. |
| PC-17 | CORRECTED | GE2019 L78, L212-216, L894; Gidney 2025 `assets/gen/logical-cost-table.tex` L10 | 5.3e9 vs 2.7e9 is confirmed (5.3 = 2 x 2.63, unexplained). The 1,399 part is refuted: Gidney's own cost table gives 1399 for n = 2048 (his text says 1409). Cain-Xu cite the table correctly. The figure says "≈6,144". |
| PC-18 | CORRECTED | L450, L476, L224, L780, L82, fig 3 | (a), (b), (c) confirmed. (d) the macros `\teccspace` and `\trsaspace` are defined but never used in the text, so they are not claims. |
| PC-19 | CONFIRMED | L515-520, L563-564 | Arithmetic right. The reader missed that production cannot overlap consumption (see Missed 2). |

## PC-06 in detail

Paper formula (L224): n_Toff = log(0.9)/[τ log(1-P_L)] with τ = 19·2d/3 for every box. With P_L(lp24) = 1e-11·(p/0.1%)^12 I reproduce the figure: 0.093% gives 9.9e7 (the ECC box), 0.065% gives 7.3e9 (the box that contains RSA-2048 at 6.5e9). So the paper's own figure says RSA-2048 needs about p = 0.065% in the balanced architecture. The text calls this "slightly reduced". The reader's 0.069% uses τ = 10 and agrees.

What remains a gap (AUTHOR):
- The runtime bars and atom counts in fig 3b carry no error rate, and the factory analysis (p_T, p_CCZ) is quoted at p = 0.1%.
- The space-efficient RSA point (τ = 43) is outside the plotted boxes; it needs about 0.061%.
- Gidney 2025's caption (L1124-1125): "The Toffolis column is expected Toffolis per factoring (not per shot)". So 6.5e9 already includes 9.2 shots, and 90% over the whole count is stricter than needed. Per shot (7.1e8 Toffolis), memory-only expected faults at p = 0.1% are 0.94 (balanced) and 4.1 (space-efficient).

## Missed

1. **Processor and factory block errors, from the paper's own fits (MODEL, AUTHOR).** The fig 4 caption gives y = a·x^9 with a = 15.65 (bb18) and y = a·x^10 with a = 18.5 (lpproc). These reproduce the plotted points only if a is a log10 prefactor (10^15.65·0.003^9 = 8.8e-8, plot shows about 1e-7; same check for lp16: 2e-7 vs text 1e-7). Then at p = 0.1%: bb18 4.5e-12, lpproc 3.2e-12 per cycle, against memory 1e-11. The processor is under surgery all the time (about 10x idle per fig 4b) and five bb18 factory blocks idle. Total per-cycle rate is 3.6x (idle processor) to 6.4x (10x surgery) the memory-only rate for balanced. Because these scale as p^9 or p^10, at p = 0.065% an idle bb18 block (9.3e-14) already exceeds the memory (5.7e-14). Required p for balanced RSA-2048 at 90% drops from 0.069% to 0.052-0.055% (full count) or from 0.083% to 0.066-0.070% (per shot). Space-efficient: 0.042-0.047% (full), 0.054-0.059% (per shot). ECC-256 balanced: 0.077-0.081% instead of 0.093%.
2. **Factory cannot pipeline (MODEL, AUTHOR, my reading).** L563-564: three factory blocks host the CCZ states and two more plus the surface patches are "additional ancillary codes". Distillation needs all five (L507). So the next batch cannot start until the three output blocks are emptied, and 120 cycles per 10 CCZ are added in series: +9% on balanced RSA (τ = 10 τ_s), +2% on space-efficient, about +6% on space-efficient once the 3x CCZ demand of PC-08 is counted. The paper says "we will neglect the time cost for producing each CCZ state" (L520).
3. **Reservoir and reloading atoms are not counted (PAPER_TEXT, AUTHOR).** Fig 1 shows "a zone for an atomic reservoir and reloading"; the totals are the four zones only (L213), while the paper says more than 50% of realistic errors are atom loss (L192).
4. **The fig 4 caption's "a" is a log10 prefactor** (and fig 2's a = 14.6 likewise); read literally the fits are off by 15 orders of magnitude. Notation slip only.
5. **Surgery was never simulated below p = 0.4%** (fig 4b), four times the operating point; "within an order of magnitude" is 9-15x at the simulated points and the gap widens toward lower p in the plot.
6. **CCZ storage idle.** In the space-efficient compile a batch of 10 CCZ states waits up to about 10·43·13.3 = 5,700 cycles in three bb18 blocks; this idle error is in item 1's factory term but not in the paper's p_CCZ.

## Unverifiable from primary sources
- The exact 50/50 Toffoli split (PC-15).
- Why 5.3e9 for Gidney-Ekera 2019 (PC-17).
- The 97-day and 102,000-atom time-efficient numbers (PC-16).
- Whether the factory can run with fewer than five blocks while outputs are held (Missed 2).
