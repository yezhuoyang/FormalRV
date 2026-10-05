# noise_budget_verify: adversarial check of the noise_budget findings (CainXu 2026, arXiv 2603.28627)

Read-only. Nothing built, compiled or replayed. I re-ran `noise_budget_calc.py` (output byte-identical to
`noise_budget_calc.out`; my copy is `noise_budget_verify_rerun.out`) and a few lines of extra arithmetic.
Paper = `Library/2603.28627/source/main.tex`; figures read from `figure_2/3/4.pdf` (pdftotext and the rendered PNGs
`paper_claims_verify_fig2-1.png`, `fig3-1.png`, `fig4-1.png` in the scratchpad).

## Verdict table

| id | verdict | one line |
|---|---|---|
| NB-1 | CONFIRMED | Formula, fits and Fig. 3a legend reproduce; at 0.1% no benchmark meets the paper's 90% box |
| NB-2 | CONFIRMED | 90% boxes are balanced-only; space-efficient runs are 3.8-4.3x longer |
| NB-3 | CORRECTED | Core claim holds; the "+43" factory term is a loose upper bound (factory is busy about 9% of the time) |
| NB-4 | CONFIRMED | 28(2e-6)^2 = 1.12e-10; 6.5e9 x 1e-10 = 0.65; holds under the paper's single-run budget |
| NB-5 | CORRECTED | The 97-day circuit is Gidney-Ekera (Ref. 34), not unidentified; 5.3e9 is about 2x GE's 2.7e9; "d = 20 gives > 4" should read 3.5-4.2 |
| NB-6 | CONFIRMED | With added context: the authors chose slope d/2 because the measured slope is steeper ("To be conservative") |
| NB-7 | CONFIRMED | Three noise channels, no idle/loss channel; quotes correct |
| NB-8 | CORRECTED | Facts correct; implication overstated. On the one-run reading nothing extra is unaccounted. Applies to Gidney 2025 runs only |
| NB-9 | CORRECTED | Counts match vm.json. V is not a count of 5,278-qubit blocks (threshold is 2 qubits); the "100x = 11.2 x 11" split is inconsistent; L is MODEL |
| NB-10 | CONFIRMED | 16 blocks is our register; the same mixing applies to the "another 1.1" CCZ in the same sentence |
| NB-11 | CONFIRMED | Declarations present, oleans exist; LocationNoise is imported only by the Gidney2025 PrintedSpec, never by CainXu |
| NB-12 | CONFIRMED | Arithmetic correct; "d of about 28" is a one-step extrapolation, label it as such |

## Checks per finding

### NB-1
- l.224 quote verbatim: "n_Toff. = log(0.9)/[tau_Toff log(1-P_L)], where tau_Toff = 19 * 2d/3, and P_L is the extrapolated block
  error rate per cycle of the memory code" and "whereas RSA-2048 and DH-2048 require slightly reduced physical error rates". Correct.
- Legend (pdftotext of figure_3.pdf): lp20 p = 0.048/0.055/0.070%, lp24 p = 0.065/0.075/0.093%. Correct.
- Box heights read off the rendered Fig. 3a: lp24 0.065% top about 7e9, 0.075% about 1.4e9, 0.093% about 1e8. These agree with the
  reader's 7.3e9, 1.3e9, 9.9e7. So the fits 1e-11 (p/0.1%)^12 and 1e-10 (p/0.1%)^10 with d = 20 are the ones the authors used.
- RSA balanced: 6.5e9 x 10 x 40/3 = 8.67e11 cycles = 1.0e4 days (l.80). 8.67 expected failures at 1e-11. p <= 0.069%. Correct.
- Fair-attribution note: the paper does disclose the requirement (legend 0.065%, text "slightly reduced"). The gap is that every rate
  in the text is quoted at 0.1% and the 35% reduction (about 176x in P_L) is called "slightly". The paper's 0.065% is computed with
  19 tau_s per Toffoli, which is conservative for RSA balanced (10 tau_s).

### NB-2
- l.218: "can be executed in the balanced architecture with 90% total success probability". Correct.
- Space-efficient RSA: 6.5e9 x 43 x 40/3 = 3.73e12 cycles = 4.31e4 days; figure prints 4.3e4. So tau_s = 40/3 (d = 20) is what the
  figure uses even though the space-efficient processor is bb18. 37 expected failures; p <= 0.061%. Correct.
- ECC(1) space-efficient: 9e7 x 72 x 40/3 = 8.64e10 = 1.0e3 days (figure). Correct.

### NB-3
- l.209 verbatim: "Numerical simulations indicate that the logical error rates of the surgery gadgets are within an order of magnitude of
  the processor and factory code, comparable to the lp20 and lp24 error rates in Fig. 2a. Therefore, we take the memory zone error rate
  as an approximation for the total architecture error rate." Correct.
- l.452: one gadget, bb18, tau_s = 15; "We expect similar behavior for the larger gadgets ... and leave detailed simulations to future work". Correct.
- Fig. 4b, my reading: idle/surgery at p = 0.4% about 2e-6 / 2e-5; 0.5% about 2e-5 / 3e-4; 0.6% about 2e-4 / 1.5e-3; 0.7% about
  1e-3 / 1e-2. Ratio 8-15x. The reader's range is right, and "within an order of magnitude" is at or past its edge.
- Correction: "five bb18 factory blocks up to +43" charges five blocks for every cycle. In balanced RSA the factory makes 10 CCZ in 120
  cycles (l.520) while 10 Toffolis take 10 x 10 x 13.3 = 1,333 cycles, so distillation is active about 9% of the time; the rest of the
  time at most the output blocks hold states. A defensible range is about 4 (active distillation only) to 43 (all five blocks always
  charged). The paper states neither. The processor terms (+8.7 idle, up to +87 under surgery) stand as "up to" figures because the
  processor rate is itself quoted as "<~ 1e-11".

### NB-4
- l.513, l.518, l.520 quotes correct. 28 (2e-6)^2 = 1.12e-10. 0.05/6.5e9 = 7.7e-12, p_T <= 2.6e-7. Correct.
- Context: this is on the paper's single-run 90% framing. Per shot (NB-8) the CCZ term is 0.07.

### NB-5
- l.755, l.766 quotes correct. 97 d = 8.38e9 cycles. 5.3e9 x 1e-10 = 0.53. 6144/1480 x 8.38e9 x 1e-11 = 0.348. Correct.
- Correction 1 (missed identification): figure_3.pdf labels the time-efficient bars "Ref. [34]: approx 6,144 log. qubits, 5.3e9 Toff.
  gates"; main.bbl entry 34 is `gidney2019how` (Gidney-Ekera), and the Fig. 3 caption (l.218) says "the time-efficient architecture uses the
  circuit in Ref. gidney2019how". 6,144 = 3n. GE2021 itself states 2.7e9 Toffolis (`Library/1905.09749/source/main.tex` l.216, abstract l.78).
  So the paper's 5.3e9 is 1.96x GE2021's count, with no derivation. It is not "underived from nothing": it is GE2021 roughly doubled,
  presumably for the carry-lookahead adder.
- Correction 2: "at the d = 20 the appendix names, more than 4" uses the lp20^{3,7} rate 1e-10. The paper also has a d <= 20 code quoted
  at <~1e-11 (lp20^{3,5}, 148 logical per block, l.323): 6144/148 blocks x 8.38e9 x 1e-11 = 3.5. So the d = 20 figure is 3.5-4.2, not
  "more than 4"; the conclusion (no 90% at d = 20) is unchanged.
- All of this borrows rates from codes the time-efficient appendix does not use (l.230 "codes in upcoming work"). MODEL only.

### NB-6
- l.185 quotes correct. Context the reader left out: "the fitted values of b for lp20 and lp24 are larger than d/2, the theoretical
  maximum value as p -> 0. To be conservative, we therefore fit the form y = a x^{d/2}". The authors' choice is conservative relative
  to the observed slope; the reader's point (d is only an upper bound, single anchor) is still valid.
- Figure reading: the lowest lp20/lp24 points are at p of about 0.25% and about 1e-6 (the lp24 fit gives 6e-7, lp20 9.5e-7 there). The
  error-bar range 2e-7..1.5e-6 cannot be read to better than a factor of about 2. Extrapolation span 6e-7 -> 1e-11 is 4.8 decades.
- The log10 reading of the printed constants checks out: 10^18.5 x (0.004)^10 = 3.3e-6, which is the lowest lp20^{3,5} point in Fig. 4a;
  10^14.6 x (1e-3)^7.1 = 2e-7.
- The d_eff = 16-18 rows (up to 1e-9) are speculative; the paper gives no evidence the distance is that low.

### NB-7
- l.526-530: three channels (after CNOT, after preparation, before measurement). No idle channel. l.192, l.626, l.226 quotes correct.
- LOGICAL_NOISE_LOCATIONS.md section 2 confirms our model charges per carrier-round.

### NB-8
- Gidney 2025 l.1124 "The Toffolis column is expected Toffolis per factoring (not per shot)."; l.1217-1219 divide by 93.3%. Correct.
- grep of the paper: no "shot", "retry" or "repetition". Correct.
- Arithmetic: per shot 8.67/9.2 = 0.94 and 0.65/9.2 = 0.07; survival exp(-1.01) = 0.36; x2.75. Correct.
- Correction of the implication: on the one-run reading, the paper's own budget (p <= 0.065%) already covers all 6.5e9 Toffolis, and is
  conservative with respect to shots. Nothing further is unaccounted. The x2.7 runtime factor arises only if one insists on p = 0.1%.
  So this is a clarification of NB-1, not an independent gap.
- Scope: applies to the space-efficient and balanced runs (Gidney 2025). The 97-day run uses GE2021, which is a single run.

### NB-9
- vm.json fields re-read: status LOCATION_COUNT_ONLY; location.mode "count_only: capacity and budget checks skipped"; machine qubits and
  decoders 1e12; qubit_ns_all 155955684172934172; qubit_ns_block_allocations 126187198805078580; decode_syndrome 366828;
  magic |CCZ> 21743; decoded rounds 8823786; runtime_upper_bound_ns 186888087444; initial_data_qubits 121394 (= 23 x 5278);
  peak_qubits_upper_bound 72582860. All match.
- 186.888 s x 504,192 / 86,400 = 1,090.6 d. V = 1.193e13, M = 1.85e11, Q = 1.096e10. Break-evens 8.4e-15, 5.4e-13, 9.1e-12. p = 0.0554%. Correct.
- Correction 1: the JSON says `block_allocation_threshold: 2`, and `block_rounds`, `round_ns` are null and `data_blocks` is 0. So
  "block allocations" here means every allocation of 2 or more qubits, not allocations of at least 5,278 qubits as in the older g33_b
  run described in LOGICAL_NOISE_LOCATIONS.md section 5b. V is qubit-time divided by (5,278 x 1.01 ms): block-equivalents of everything
  multi-qubit (ancilla systems, factory outputs, patches), each charged at the lp24 rate. It is an upper-bound normalisation, not a count
  of lp24 block-rounds. The round length 1.01 ms comes from the compiler's span report (`te/sw/pk20_m1234/end.txt`), not from the VM.
- Correction 2: the split "100x = 11.2x runtime x about 11x space (158 vs 14.2)" does not multiply out. 158 uses qubit_ns_all; V uses
  qubit_ns_block_allocations (127.9 block-equivalents). 14.2 uses the 7,177-qubit footprint while ours divides by 5,278 data qubits.
  Consistent versions: 127.9/14.2 = 9.0 and 9.0 x 11.1 (rounds) = 100; or, both at 5,278, 127.9/19.3 = 6.6 and a total of 74x.
- Correction 3: evidence level. Counts are VM count-only (capacities unchecked); L = 119 + 1.1 and the break-even p are MODEL.
- On Q: 21,743 per lookup-addition is close to 10n = 20,480 (in-place carry-lookahead, gadget `qclaInPlace`) plus a 1,024-entry lookup.
  The paper's 5.3e9 is 10,512 per lookup-addition; GE2021's is 5,355. So the 2.07x is most likely adder-construction accounting, not
  the all-taken bound. Still OPEN because the paper gives no derivation.

### NB-10
- LOGICAL_NOISE_LOCATIONS.md l.164-166 and GAP_LEDGER.md l.292, l.297-300 read as the reader says. 16 x 8.38e9 x 1e-11 = 1.34.
- The paper's footprint: 6,144 + 2,026 logical (l.774) at 1,480 per block = 5.5 blocks -> 0.46. Correct.
- Addition: the same sentence's "and the CCZ states another 1.1" also uses our Q (1.1e10) on the paper's schedule; the paper's own is 0.53.

### NB-11
- `LocationNoise.lean`: chain_close l.53, located_close l.86, stochastic_within l.99, event_close_half l.134, chan_mix l.151,
  success_close l.190; no `sorry`. `.lake/build/lib/lean/FormalRV/Descent/Passes/LocationNoise.olean` exists (2026-10-01 22:00), newer than
  the source. CainXu `PrintedSpec.olean` exists (2026-10-02 05:13), newer than its source (10-01 18:49).
- `grep -l LocationNoise` over FormalRV/*.lean: only `Audit/Gidney2025/Semantic/Compilation/PrintedSpec.lean` and the file itself. Not used by CainXu.
- Both `LocationNoise.lean` and CainXu `PrintedSpec.lean` are untracked in git (`??`).
- Ledger l.246-248: the K = 504,192 point is cm = 29 with Pr >= 0.933356 - E - L; 0.99195 belongs to cm = 38 (K = 506,616). The reader
  states both; the one matching the 504,192 multiplier used in NB-9 is 0.933.

### NB-12
- l.303 bound and l.307 "corresponding to a distance of d <= 24" confirm no headroom in the 3x7 and 3x5 families.
- f^(-1/12): 11.2 -> 0.818, 100 -> 0.681. Table values re-computed. Correct.
- "d of about 28" rests on one step (lp20 -> lp24, both extrapolated, both quoted with "<~"). Keep as a rough indication only.

## Missed by the reader

1. The 97-day circuit is GE2021 (Ref. 34), 3n = 6,144 qubits, and 5.3e9 is about 2x GE2021's stated 2.7e9 Toffolis. This identifies
   where the figure-only number comes from and what our 1.096e10 should be compared against.
2. The memory experiment measures one basis only (l.539: |+>^k preparation, X-basis readout, "Logical observables are defined by the
   logical X-bar operators"). The quoted block error rate therefore covers one error type; counting both could raise P_L by up to 2x.
   Fig. 4b averages X and Z for surgery; Fig. 2a does not say so.
3. Fig. 3a's formula uses 19 tau_s per Toffoli for every benchmark. That is conservative for RSA balanced (10 tau_s) and optimistic
   for any space-efficient run (43 or 72 tau_s).
4. The decoder: an ensemble of five BP-LSD instances, 100 BP iterations, order-5 exhaustive LSD, on windows of d/2 cycles (l.547). The
   block rates assume this decoder runs within the cycle budget; no decoding-time or windowed real-time decoding effect enters P_L.
5. The surgery cycle count for the space-efficient processor: text says tau_s = 15 for bb18 (l.452), factory text uses d_proc = 20
   (l.520), and the runtime figure uses 40/3. The cycles per surgery, and hence the timelike protection, are not consistent across sections.
6. vm.json `block_allocation_threshold` is 2 in the current kernel report, unlike the older run the design doc describes; the design
   doc's section 5b numbers (V = 1.9e13, L about 192) and its definition of V are stale relative to the installed artifact.
7. Time-efficient surgery evidence: l.228 says parallel surgery has "comparable performance to an idling code block in numerical
   benchmarks on approx 10 PPMs", extrapolated to P = 1,160 parallel Toffolis. No error rate is given at that scale.
