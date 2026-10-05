# paper_claims: claim set and cost model of Cain, Xu et al. 2026 (arXiv 2603.28627)

Source read in full: `Library/2603.28627/source/main.tex` (791 lines). Line numbers below are of that file ("L123").
Figure 3 annotations were extracted with `pdftotext -layout Library/2603.28627/source/figure_3.pdf -`.
Re-derivations: `paper_claims_rederive.py` in this scratchpad (pure arithmetic, runs in < 1 s).
Evidence labels: PAPER_TEXT = stated by the paper; MODEL = my arithmetic on the paper's own stated inputs.
Nothing in this file is a compiled, VM or Lean result. This dimension did not open the audit artifacts.

## 1. Headline resource claims

| # | Claim | Value | Where | Reproduces from paper inputs? |
|---|---|---|---|---|
| H1 | Space-efficient, lp20 memory (1224 logical) | 9,739 atoms | L66, L213, table L618 | Yes, exactly |
| H2 | Space-efficient, lp24 memory (1480 logical); the RSA-2048 point | 11,033 atoms | L69, L213, L618, Fig. 3b | Yes, exactly |
| H3 | Balanced, lp20 memory | 11,961 atoms | L67, L618 | Yes, exactly |
| H4 | Balanced, lp24 memory; the RSA-2048 point | 13,255 atoms | L70, L179, L618, Fig. 3b | Yes, exactly |
| H5 | RSA-2048 space-efficient runtime | 4.3e4 days (macro "4x10^4 days", L79, macro unused in text) | Fig. 3b | Yes with tau_toff = 43 tau_s and tau_s = 13.33: 43,132 d. But 43 itself does not reproduce (see I1) |
| H6 | RSA-2048 balanced runtime | 1.0e4 days | L80 (unused macro), Fig. 3b | Yes: 10 x 13.33 ms x 6.5e9 = 10,031 d |
| H7 | RSA-2048 time-efficient P = 1,160 | 97 days, ~102,000 atoms (+28,000 / -4,000) | L81, L164, L228, L230, L236, L780 | Only approximately (space 105k-115k in my reading; time not derivable, see T-E below) |
| H8 | RSA-2048 time-efficient P = 100 | 8.7e2 days; 68,000 atoms in Fig. 3b, 67,000 (+4,000 / -3,000) in text | Fig. 3b, L780 | Space yes: 68,005 (gamma=2), 64,655 (gamma=1), 72,205 (gamma=3). Text/figure disagree by 1,000 |
| H9 | ECC-256 space-efficient | 1.0e3 days (Fig. 3c), 9,739 atoms; macro `\teccspace` says "1 year" (L82, unused) | Fig. 3c | 72 x 13.33 ms x 9.0e7 = 1,000 d. The stale macro "1 year" is wrong by 2.7x but is not printed |
| H10 | ECC-256 balanced | 264 days, 11,961 atoms | L83, L226, Fig. 3c | Yes: 19 x 13.33 ms x 9.0e7 = 264 d |
| H11 | ECC-256 time-efficient | 10 days at P = 130, 26,000 atoms (+5,000 / 0); 52 days at P = 20, 19,000 (+3,000 / -2,000) | L84, L228, L230, L780, Fig. 3c | Not re-derived (ECC is outside the audit) |
| H12 | Title / abstract | "as few as 10,000 reconfigurable atomic qubits" | L117, L141 | 9,739 is the lp20 space-efficient point. It holds at most 1,224 (1,220 with a low-weight basis) logical qubits, so it is an ECC-256 compilation (1) point (1,200 logical qubits per Fig. 3c), not an RSA-2048 point. RSA-2048 (1,399 logical qubits per Fig. 3b) needs lp24: 11,033 |

Circuit inputs printed in Fig. 3 (pdftotext): RSA-2048 "Ref. [18]: 1,399 log. qubits, 6.5 x 10^9 Toff. gates" (Gidney 2025); "Ref. [34]: 6,144 log. qubits, 5.3 x 10^9 Toff. gates" (Gidney-Ekera 2019, used for time-efficient); ECC-256 "(1): 1,200 log. qubits, 9.0 x 10^7 Toff."; "(2): 1,450 log. qubits, 7.0 x 10^7 Toff.".

Fig. 3a legend (physical error rates needed for 90% success, balanced, tau_toff = 19 x 2d/3): six entries garbled by pdftotext, readable as lp20 at p = 0.048%, 0.055%, 0.070% and lp24 at p = 0.065%, 0.075%, 0.093% (assignment of each to a circuit is not recoverable from the text layer; L224 states ECC needs 0.093% with lp24 and 0.070% with lp20 for compilation (1)).

## 2. Physical / machine model the paper assumes

| Item | Paper value | Line | Note |
|---|---|---|---|
| QEC (stabilizer measurement) cycle | 1 ms, assumed | L177 "Here we assume a 1 ms stabilizer measurement cycle. Although realizing this in practice may require technological development" | Single lumped number. No separate gate, measurement, reset or transport times enter any estimate |
| Gate time / idle between gates (context only) | "~200 ns gate operations separated by idle periods of >~200 us" | L175 | Present experiments. With the simulated schedule (Delta_X + Delta_Z CNOT layers, L534; weight-10 checks, merged-code degree 12) a cycle has >= 20 layers, i.e. >= 4 ms at 200 us per layer |
| Readout / motion | "100 us to several ms"; prior work "several ms per stabilizer measurement cycle" | L177 | |
| Physical error rate | p = 0.1% quoted for all code numbers; circuit-level depolarizing on CNOT, prep, measurement only | L192, L526-531 | No idle noise, no transport noise, no atom loss in the simulated model. Loss is invoked only as a possible improvement (L192, L518) |
| Memory codes | lp16 [[2610,744,<=16]], lp20 [[4350,1224,<=20]], lp24 [[5278,1480,<=24]]; weight 10; rate ~0.28 | L55-57, L338-370, table L391-395 | Distances are upper bounds from BP-OSD sampling (L307) |
| Memory block error / cycle at p = 0.1% | lp16 ~1e-7; lp20 <~1e-10; lp24 <~1e-11 ("~1e-11" at L192) | L338, L354, L370 | Extrapolated with y = a p^(d/2) through the single lowest-p data point (L185) |
| Processor codes | bb18 [[248,10,<=18]] weight 6 (space-efficient); lp(3,5) [[1122,148,<=20]] weight 8 (balanced); both <~1e-11 / cycle at 0.1% | L58-59, L323, L381 | Fit y = 18.5 p^10 and 15.65 p^9 (L403) |
| Factory | 5 bb18 blocks (3 output, 1 T block, 1 herald) + 10 [[49,1,7]] surface patches; 8T-to-CCZ; cultivation p_T ~1e-6; p_CCZ ~ 28 (2 p_T)^2 ~ 1e-10; 10 CCZ per 8 x (5 + 2x5) = 120 cycles | L507-520, L626 | Space 5 N_f + k_f N_s = 2,565. Injection-surgery ancilla not counted (L515) |
| Footprint rule | N = n + floor((n-k)/2): data plus ONE basis of check ancillas, X and Z measured sequentially | L213, L270, L626 | |
| Surgery | low-rate (one PPM per gadget), graph-based, ancilla built dynamically per target operator | L437, L446-448 | |
| Surgery duration | tau_s = 2d/3 cycles, d = processor distance | L211, L279, L489 | Benchmarked value is tau_s = 15 on bb18 (L403, L452), runtimes use 13.33 |
| Operation zone | N_A = 894 / 924 (space-efficient, lp20 / lp24), 1,874 / 1,904 (balanced) | L489, L615 | = sum over the three Table rows of (qubits + X-checks) |
| Parallelism (space-efficient, balanced) | none: "Toffoli gates and PPMs are executed sequentially" | L226 | One PPM at a time through one operation zone |
| Parallelism (time-efficient) | P CCZ produced and consumed at once; parallel PPM layers assumed; 3 tau_s = 2d per Toffoli layer | L753, L766 | "Our goal is not to specify concrete circuits or instruction sets" (L755) |
| Decoder | ensemble of 5 BP-LSD, 100 min-sum iterations, LSD order 5 | L547 | Accuracy only. No decoding time, throughput or reaction time appears anywhere in the paper (grep for "reaction": 0 hits) |
| Architecture error rate | "we take the memory zone error rate as an approximation for the total architecture error rate" | L209 | Processor, factory, surgery and CCZ errors are not in the budget |
| Success target | 90% total: n_Toff = log(0.9) / [tau_toff log(1 - P_L)] | L224 | |

## 3. Algorithm-level construction

The paper does not build or modify a Shor circuit. It takes published Toffoli and qubit counts and multiplies by an amortized time per Toffoli.

- RSA-2048, space-efficient and balanced: Gidney 2025 (residue-number-system / approximate modular exponentiation variant), 1,399 logical qubits, 6.5e9 Toffolis (Fig. 3b; L218).
- RSA-2048, time-efficient: Gidney-Ekera 2019 (windowed, coset, oblivious runways, Ekera-Hastad), with ripple-carry adders replaced by Draper carry-lookahead adders as a "proxy" (L751, L780).
- ECC-256: Babbush et al. 2026 compilations (1) and (2).
- Toffoli mix assumed for Gidney 2025: "approximately 50% of the Toffolis arise from lookups on roughly 6 address bits with word-size at most 33, and the remaining 50% of Toffolis arise from adders on at most 33 bits" (L721). No derivation is given. Gidney 2025's own parameters at n = 2048 are w1 = 6, w3 = 3, w4 = 5, f = 33, l = 21, m = 1280 (`Library/2505.15917/source/main.tex` L1166). I did not verify the 50/50 split.
- Adder: Gidney variant of the ripple-carry adder, q_A Toffolis + q_A measurements on 3 q_A qubits (L635). Split adder 25 q_A tau_s; controlled 30 q_A tau_s (2 q_A Toffolis); adder that fits in the processor 13 q_A tau_s (L637-654).
- Lookup: unary iteration (Babbush 2018), 2^qa Toffolis + 2^qa measurements, 2 qa + qw qubits (L676). Fits: (4(2qa+qw) + 5 x 2^qa) tau_s. Balanced split: ceil(qw / (kp - 2qa)) copies. Space-efficient: ceil(qw/(kp-3)) copies, "~ 15 qw / (kp - 3) 2^qa tau_s" (L684-700). The split repeats the address Toffolis once per copy (L689).
- Per-unit cost: tau(C_i) = (4 m_i + 4 beta_i + gamma_i) tau_s (L583); floor tau_toff >= 8d/3 (L211).
- Amortized tau_toff (table L713-714): RSA 43 tau_s (space-efficient), 10 tau_s (balanced); ECC 72 and 19.
- Not mentioned at all: coset / runway handling, phase-estimation / QFT stage, measurement-based unlookup phase fix-ups, number of shots, classical control.

## 4. Re-derivations (script output)

### 4.1 Space: reproduces exactly

| Block | n + floor((n-k)/2) | Paper |
|---|---|---|
| lp20 | 4350 + 1563 = 5,913 | 5,913 |
| lp24 | 5278 + 1899 = 7,177 | 7,177 |
| bb18 | 248 + 119 = 367 | 367 |
| lp(3,5) processor | 1122 + 487 = 1,609 | 1,609 |
| Resource | 5 x 367 + 10 x 73 = 2,565 | 2,565 |
| Operation (qubits + X-checks) | SE: 542 + 293 + 59 = 894 (lp20), 572 + 293 + 59 = 924 (lp24); BAL: 542 + 1273 + 59 = 1,874, 572 + 1273 + 59 = 1,904 | same |
| Totals | 9,739 / 11,033 / 11,961 / 13,255 | same |

### 4.2 tau_toff

| Quantity | Paper | Recomputed | Verdict |
|---|---|---|---|
| RSA SE lookup, 15 qw/(kp-3) | ~71 | 70.7 | ok |
| RSA SE mix "0.5 x 25 + 0.5 x 71" | ~43 (L723) | 48.0 | DOES NOT REPRODUCE. 0.5 x 15 + 0.5 x 71 = 43.0, i.e. 43 is obtained only with the controlled-adder rate 15, not the printed 25 |
| RSA SE lookup, exact printed formula (L697-698) | approximated as 71 | 76.4 with word chunk kp-3 (5 copies), 61.1 with kp-1 as printed (4 copies) | formula prints kp-1, text and approximation use kp-3 |
| RSA BAL lookup 4qw/2^qa + 5 | ~7 | 7.06 (exact form 7.81) | ok |
| RSA BAL mix | ~10 | 10.03 | ok |
| ECC SE mix | ~72 | 72.5 | ok |
| ECC BAL mix | ~19 | 18.6 | ok |

### 4.3 Runtime at 1 ms per cycle (days)

| Case | tau_s = 12 (2x18/3, bb18) | tau_s = 13.33 (d = 20) | tau_s = 15 (benchmarked) | Paper |
|---|---|---|---|---|
| RSA SE, 43 tau_s | 38,819 | 43,132 | 48,524 | 4.3e4 |
| RSA SE, 48 tau_s (the printed mix) | 43,333 | 48,147 | 54,167 | - |
| RSA BAL, 10 tau_s | 9,028 | 10,031 | 11,285 | 1.0e4 |
| ECC SE, 72 tau_s | 900 | 1,000 | 1,125 | 1.0e3 |
| ECC BAL, 19 tau_s | 238 | 264 | 297 | 264 |

So the paper uses tau_s = 13.33 (d = 20) for the bb18 processor too, although L211 says d is the processor distance (18 gives 12) and the only surgery simulation used 15.
In years: RSA-2048 space-efficient ~118 years, balanced ~27.5 years.

### 4.4 Logical-error budget (paper's own formula, P_L(lp24) = 1e-11 x (p/0.1%)^12)

Check: with tau_toff = 19 x 13.33 and p = 0.093% the formula gives n_Toff = 9.9e7, matching the paper's statement that ECC-256 (9.0e7) needs p = 0.093% (L224). So the model below is the paper's.

| Case | cycles | P_L needed for 90% | p needed | expected memory faults at p = 0.1% | survival at p = 0.1% |
|---|---|---|---|---|---|
| RSA balanced, 6.5e9 Toffolis | 8.67e11 | 1.2e-13 | 0.069% | 8.7 | 1.7e-4 |
| RSA space-efficient | 3.73e12 | 2.8e-14 | 0.061% | 37 | 6.5e-17 |
| RSA balanced, one shot (6.5e9 / 9.2) | 9.4e10 | 1.1e-12 | 0.083% | 0.94 | 0.39 |
| RSA space-efficient, one shot | 4.05e11 | 2.6e-13 | 0.074% | 4.1 | 0.017 |

The "one shot" rows use Gidney 2025's 9.2 expected shots (`Library/2505.15917/source/main.tex` L1216); the paper's formula treats all 6.5e9 Toffolis as one error-free run, which is conservative. Either way RSA-2048 does not meet 90% at the p = 0.1% used for every quoted code number; the paper says only "RSA and DH-2048 require slightly reduced physical error rates" (L224).

### 4.5 CCZ error budget (not in the paper's budget)

p_CCZ = 28 (2 x 1e-6)^2 = 1.12e-10 (L513, L520).
- 6.5e9 Toffolis: 0.73 expected faulty CCZ, survival 0.48.
- per shot (7.1e8): 0.079, survival 0.92.
- space-efficient with the lookup split (5 copies on the lookup half, so ~3x CCZ consumed): 2.2 expected over the full count.

### 4.6 Both-bases footprint (sensitivity, MODEL)

The simulated syndrome circuit keeps X and Z ancillas alive together ("Finally, all ancillas are measured and reset", L536), while the space count charges one basis. With N = 2n - k and operation zone = qubits + X + Z checks: 12,505 / 14,149 / 15,366 / 17,010, i.e. +28% on every column.

### 4.7 Time-efficient architecture

Space, my reading of L774-778 (logical = 3n + 0.002 n lg n + n - 2 lg n = 8,215; processor at rate r with one-basis checks; 5 factory blocks of P logical; P/n_batch surface patches of 73; operation = gamma x 6P/r less freed surface + 2 factory blocks):
- P = 100, r = 20%: 64,655 / 68,005 / 72,205 for gamma = 1 / 2 / 3 when ancilla includes one-basis checks. Matches Fig. 3b's 68,000 and the +4,000 / -3,000 range. The text's central value 67,000 (L780) disagrees with the figure.
- P = 1,160, r = 30%: 105,408 (operation zone fully absorbed by freed qubits) to 115,268 at gamma = 2; paper 102,000. Not reproduced exactly (3-13% high); 42,340 of it is 580 surface patches.

Time: the paper gives no tau_toff for the Gidney-Ekera 2019 circuit and no Toffoli-per-layer profile. With my model (CLA ~10n Toffolis, 44 layers, batch = 8 x 15 x n_batch + 40 cycles) the average speedup is ~13 (P = 100) and ~124-149 (P = 1,160); these imply a serial baseline of ~1.14e4-1.45e4 days, and the ratio 870/97 = 9.0 is matched by 124/13.1 = 9.4. The 97-day figure is therefore plausible under the stated proxy but cannot be derived from stated inputs. It is an adder-only proxy applied to the whole circuit (L751), and the parallel surgery it needs is assumed (L753-755).

Cited count mismatch: Fig. 3b attributes "5.3 x 10^9 Toff. gates" and 6,144 qubits to Gidney-Ekera 2019, whose own table gives 2.7 billion Toffoli + T/2 at n = 2048 and 3n + 0.002 n lg n = 6,189 qubits (`Library/1905.09749/source/main.tex` L78, L212-216). The factor ~2 is not explained in the paper. Similarly 1,399 logical qubits for Gidney 2025, whose text gives a peak of 1,409 (`Library/2505.15917/source/main.tex` L1167); I did not locate 1,399 in that source's text.

## 5. Internal inconsistencies and omissions (all AUTHOR unless stated)

| ID | Issue | Evidence | Effect |
|---|---|---|---|
| I1 | tau_toff(RSA, space-efficient) arithmetic | L723 "0.5 . 25 tau_s + 0.5 . 71 tau_s ~ 43 tau_s"; the sum is 48 | headline 4.3e4 days should be 4.8e4 by the paper's own inputs (+12%) |
| I2 | tau_s for bb18 | L211 "2d/3 ... where d is the processor code distance" (18 gives 12); runtimes use 13.33; simulation L452 "tau_s = 15 ~ 2d/3" | -10% / +12.5% on space-efficient runtimes |
| I3 | RSA-2048 fails the 90% target at p = 0.1% | L224 "slightly reduced physical error rates" | needs p ~ 0.069% (balanced) / 0.061% (space-efficient); at 0.1% survival 1.7e-4 / ~0 over the full count |
| I4 | CCZ infidelity left out of the budget | L209, L198 "logical error rate <~ 1e-10" | 0.73 expected faulty CCZ over 6.5e9 Toffolis |
| I5 | Lookup split multiplies Toffoli (CCZ) count | L689 "increases the total Toffoli count of the lookup by a factor of ceil(qw/(kp-2qa))"; L691 for space-efficient | 5x on the lookup half in space-efficient RSA; time is charged, the extra CCZ error is not |
| I6 | Space-efficient lookup formula | L697 uses kp-1, L699 and L691 use kp-3 | 61 vs 76 tau_s per Toffoli |
| I7 | bb18 operator weight | L450 "logical (resp. physical) weights 11 (resp. 104) for bb" vs table L476 "|P| = 9"; bb18 has k = 10, so 11 is impossible | typo, but it is the operator that sizes the operation zone |
| I8 | Operation zone sized from sampled X-type operators only | L450 "maximum-physical-weight example among 10^5 randomly sampled logical multi-qubit X operators"; L454 Y-type "readily extend" | not a worst case over the 4^148 Paulis PBC produces; Y/mixed and memory-side Z gadgets not built; bridges excluded (L448) |
| I9 | Usable memory k | L450 low-weight basis for "1,220 (resp. 1,476) logical qubits" | usable k is 1,220 / 1,476, not 1,224 / 1,480 as used at L224 |
| I10 | Factory injection surgery ancilla not counted | L515 "we neglect it here and do not include it into the space cost of the operation zone ... justified if we can pipeline" | the operation zone is busy 100% of the time with sequential PPMs (L226), so the pipelining argument has no slack |
| I11 | One-basis ancilla count vs simulated circuit | L626 vs L536 | +28% atoms if both bases are held |
| I12 | Larger surgery gadgets not simulated | L452 "We expect similar behavior for the larger gadgets ... leave detailed simulations to future work" | only the bb18 gadget has an error-rate benchmark; lp(3,5) (balanced) and memory gadgets have none |
| I13 | No decoder latency / reaction time | no occurrence in the paper; PBC PPMs and CZ fix-ups are adaptive (L576) | every adaptive PPM is charged zero classical delay |
| I14 | Real-time gadget construction | L448 "one must construct the distinct surgery gadgets in real-time"; "O(exp(k_p))" distinct ancilla systems for the processor | classical cost acknowledged, not charged |
| I15 | 1 ms cycle folds in all transport and reconfiguration | L177; L175 gives 200 us idle between gate layers today | runtime scales linearly with cycle; operation-zone reconfiguration between PPMs has zero time |
| I16 | Extrapolated error rates | L185 single-point fits with exponent d/2; distances are upper bounds (L307) | P_L values at 0.1% are 3-5 orders below simulated data |
| I17 | Noise model has no idle, transport or loss errors | L526-531 | |
| I18 | Stale/unused macros and figure-text mismatches | L82 "1 year" vs Fig. 3c 1.0e3 days; L780 67,000 vs Fig. 3b 68,000 | cosmetic |
| I19 | Cited Toffoli count for Gidney-Ekera 2019 | Fig. 3b 5.3e9 vs 2.7e9 in the source | unexplained factor 2 |
| I20 | Toffoli mix for Gidney 2025 asserted, not derived | L721 | the whole tau_toff rests on a 50/50 split and "word-size at most 33"; not verified here |
| I21 | Abstract's "10,000" is not an RSA-2048 number | L141, L213, Fig. 3 | RSA-2048 minimum is 11,033 at ~118 years |

## 6. Not confirmed

- Whether Gidney 2025's 6.5e9 is the expected total over 9.2 shots (I believe so from its L1124/L1216 context, not checked against its table image).
- The 50/50 lookup/adder split and adder/lookup sizes for Gidney 2025.
- Origin of 5.3e9 for Gidney-Ekera 2019 and of 1,399 vs 1,409.
- Exact derivation of 97 / 870 days and of 102,000 atoms.
- Assignment of the six Fig. 3a legend entries to circuits.
- Whether the repo's CainXu2026 machine spec matches these inputs (other dimensions).
