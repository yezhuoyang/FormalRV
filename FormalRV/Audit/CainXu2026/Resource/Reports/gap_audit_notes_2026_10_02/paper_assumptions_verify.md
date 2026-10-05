# Adversarial verification of dimension `paper_assumptions` (Cain–Xu 2026, arXiv 2603.28627)

Verifier pass, 2026-10-02. Read-only on the repo. Nothing here is PROVED, COMPILED or VM-run by me.

What I re-checked from primary sources:
- `Library/2603.28627/source/main.tex` lines 60-115, 150-238, 296-791 (read directly), `main.bbl` entries.
- Figures 2, 3, 4 (rendered PNGs in the scratchpad: `paper_claims_verify_fig{2,3,4}-1.png`).
- `Library/2407.18393` (Cross et al.) l.736, 847, 1147, 1150, 1155.
- `Library/2510.08523` l.137, 690-695, 736.
- `Library/2607.28605/source/main_PRX.tex` l.229-231, 396-398, 1085-1117, 1163, 1621-1626, 4641-4654, 4746-4754.
- `Library/2505.15917` l.1125, 1166, 1190, 1195, 1203, 1211, 1216; `Library/1905.09749` l.124, 216, 301.
- Repo: `compiler/_scratch/cainxu-sys-20260926/te/GAP_LEDGER.md` (v4, file dated 2026-09-30), `te/sensitivity_model.out`
  (2026-09-27), `FormalRV/Audit/CainXu2026/Resource/System/{CainXu2026.machine,README.md}`,
  `FormalRV/Audit/Resource/PaperInputs/OCAML_RESOURCE_STATUS.md`, `components/CainXu2026Codes/README.md`.
- Re-ran the reader's `paper_assumptions_calc.py`: all printed numbers match the notes.
- My own arithmetic: `paper_assumptions_verify_calc.py` (same folder).

## Verdict table

| ID | Verdict | Short reason |
|---|---|---|
| PA-01 | CORRECTED | Core facts confirmed. The "0.076%" relaxation is derived wrongly; the per-shot value is 0.079-0.083%. |
| PA-02 | CORRECTED | Confirmed and can be sharpened with the paper's own Fig. 4 fits: idle processor + 5 factory blocks alone are 3.6x the memory term at 0.1% and about 10x at 0.065%. Negligible for ECC on lp20. |
| PA-03 | CONFIRMED | Quotes and arithmetic check; the data point is read off a figure. |
| PA-04 | CORRECTED | Cross et al.'s balance point is at p = 1e-3, which is this paper's headline error rate, at 7/12 = 0.58 d. The "100-430x" excess rests on an unverified premise; anchored on Cross it is about 4x at 0.065%. The ledger's x1.78 mixes two things and is not purely author-owned. |
| PA-05 | CONFIRMED | Minor: Fig. 4b surgery points run 0.4% to 0.8%, not 0.7%. |
| PA-06 | CONFIRMED | Arithmetic right. Ledger says about 1.1 (at 1e-10), reader's 1.2 uses 1.12e-10. |
| PA-07 | CORRECTED | The 200 µs figure describes today's laser duty cycle, not the proposed design. 8.7x and 21x are totals against the claim on a 2.85x model baseline, i.e. x3.1 and x7.2 from transport alone. |
| PA-08 | CORRECTED | Text facts confirmed. The per-PPM reaction charge overstates: Clifford feed-forward blocks about once per Toffoli. |
| PA-09 | CORRECTED | Quotes confirmed. "about 3e5 qubits" is a big-O with an arbitrary log base and constant. The follow-up's fixed extractor for the lp 3x5 processor removes the real-time design problem for the balanced design. |
| PA-10 | CONFIRMED | Arithmetic exact. It is a stated assumption, and under the paper's noise model (no idle error) ancilla reuse does not change P_L; the cost is cycle time. |
| PA-11 | CORRECTED | "+1,200 for mixed operators" is contradicted for the balanced design by the follow-up extractor (495 qubits + 363 X-checks for arbitrary operators, below the 813 + 460 counted). The bb18 weight-11 inconsistency is real. |
| PA-12 | CONFIRMED | Follow-up's lp20 seed gadgets are smaller than the paper's count (in the paper's favour). |
| PA-13 | CONFIRMED | MODEL level; arithmetic right. |
| PA-14 | CONFIRMED | OPEN is the right owner. |
| PA-15 | CONFIRMED | Gidney 2025 quotes check. ECC source not in Library. |
| PA-16 | CORRECTED | Space model is not reproduced (105k vs 102k; gamma sensitivities do not match). x14.7 was measured on an older kernel. 11.2x is count-only VM with parallel surgery granted. |
| PA-17 | CONFIRMED | |
| PA-18 | CONFIRMED | All four items verified against figure and text. |
| PA-19 | CORRECTED | Component-level LP24 and BB18 extraction is compiled and VM-admitted with capacity checks; there is no full small-machine workload. |

## Per-finding notes

### PA-01 (CORRECTED)
- Fig. 3a legend verified: boxes lp20 0.048 / 0.055 / 0.070 % and lp24 0.065 / 0.075 / 0.093 %. RSA-2048 (1,399 qubits, 6.5e9) sits only in the 0.065% box.
- Box tops scale as slope 12: 1e8 at 0.093% gives 7.4e9 at 0.065% and 1.3e9 at 0.075%, matching the figure. So the reader's calibration (P_L(lp24, 0.1%) = 9.9e-12) is sound.
- The boxes use tau = 19 tau_s (ECC balanced, l.224) for every circuit. At RSA's own 10 tau_s: 0.0693%. At 19: 0.0657%. Space-efficient 43: 0.0614%. All reproduced.
- Fig. 3b verified: 4.3e4 days / 11,033 qubits, 1.0e4 / 13,255, 8.7e2 / about 68,000, 9.7e1 / about 102,000.
- l.224 quote verified: "whereas RSA and DH--2048 require slightly reduced physical error rates".
- Error in the reader's favour-to-paper remark: "allowing 50% loss relaxes p to about 0.076%" applies a 50% failure allowance to the whole 6.5e9 count. The correct relaxation is the 90% criterion per shot (cycles / 9.2): balanced 0.083% (10 tau_s), 0.079% (19 tau_s), space-efficient 0.074%. Still below 0.1%.
- ECC space-efficient on lp20 (the 9,739-qubit headline): I get 0.062% (reader 0.061%). Never stated in the paper. Its runtime is 1,000 days (Fig. 3c).

### PA-02 (CORRECTED: stronger than stated for RSA, weaker for ECC)
- Quote at l.209 verified.
- The reader's "2-10x" is a guess. The paper's own fits give a number. Fig. 4 caption: lp20(3,5) "y = a x^10, a = 18.5"; bb18 "y = a x^9, a = 15.65". These a are log10 intercepts: bb18 at 0.3% gives 8.8e-8 (figure about 1e-7), lp(3,5) at 0.4% gives 3.3e-6 (figure about 4e-6), and lp16's a = 14.6, b = 7.1 gives 2e-7 at 0.1% (text: "about 1e-7").
- With those fits (MODEL, idle blocks only, no surgery penalty):

| p | lp24 memory | lp(3,5) processor | 5 x bb18 factory | total / memory |
|---|---|---|---|---|
| 0.1% | 9.9e-12 | 3.2e-12 | 2.2e-11 | 3.6 |
| 0.065% | 5.7e-14 | 4.3e-14 | 4.6e-13 | 9.9 |

- Reason: the factory code has slope 9, the memory slope 12, so lowering p to rescue RSA makes the factory blocks dominate.
- Balanced RSA at 90% over 6.5e9 Toffolis: memory only 0.069%; with idle processor and factory blocks 0.055%. Per shot: 0.083% and 0.070%. Space-efficient RSA with idle blocks: 0.047% (total) / 0.059% (per shot).
- For ECC on lp20 the paper's approximation holds: lp20 is 1.5e-10 at 0.1% and dominates; adding the blocks moves p from 0.0707% to 0.0692% (balanced) and 0.0619% to 0.0603% (space-efficient).
- Caveat on my addition: not every factory-block fault spoils the computation (distillation heralds some). It is an upper-side MODEL.
- Reader's survival table (0.39 / 0.15 / 0.009 / 8.6e-5) reproduced.

### PA-03 (CONFIRMED)
- Fig. 2 caption quote verified (l.185). lp16 fit b = 7.1 ± 0.4 against d/2 = 8 verified.
- Lowest lp24 point at p about 0.25%, about 5e-7 to 1e-6 with a large error bar (figure). The dashed lp24 line reaches 1e-12 near p = 0.085%, consistent with slope 12 from that point.
- l.539 verified: d/2 cycles, |+>^k preparation, logical X observables only.
- "Z basis about x2" is a guess, not derived.

### PA-04 (CORRECTED)
- Cross quotes verified (l.736, l.847, l.1147, l.1155).
- Missed context: the Cross experiment is at p = 0.001, which equals this paper's headline p = 0.1%, and its balance point is 7 of 12 rounds (0.58 d). So the cited source does support roughly 2d/3 at p = 0.1% for a d = 12 code. It does not cover d = 20, the LP codes, or 0.065%.
- The "100x at 0.1%, 430x at 0.065%" numbers assume the two error types balance at p = 0.4% in this paper's simulation. The paper does not report the two terms separately (Fig. 4b plots a combined surgery failure rate), so the premise is unverified. Anchoring instead on Cross (balance at 0.1%) with the same exponents gives about 4x at 0.065%. Treat the magnitude as OPEN.
- l.452 verified: the benchmark used tau_s = 15 on bb18, written as "15 ≈ 2d/3" although 2·18/3 = 12. So the only simulated gadget ran at 0.83 d, not 0.67 d. This part of the finding stands.
- R = d costing x1.5 and 14 vs 13.33 (+5%) are right.
- Ledger W1 (x1.78 = 24/13.33): `GAP_LEDGER.md` §3 does say "author". But it combines d versus 2d/3 (x1.5) with d = 24 versus 20 (x1.2). The second factor comes from our use of LP24 because the paper's time-efficient codes are unpublished. It is a waterfall model step, not a compiled number. Attribution is mixed, not purely AUTHOR.

### PA-05 (CONFIRMED)
- l.452 quote verified. Fig. 4b: surgery points at 0.4, 0.5, 0.6, 0.7, 0.8 %; ratios to idle about 9, 15, 8, 9, 1. Idle is 9 cycles, surgery 15 cycles, both reported per cycle. Nothing below 0.4%.
- At 0.5% the ratio (about 15) is above "within an order of magnitude".

### PA-06 (CONFIRMED)
- l.513, 518, 520 verified. 28·(2e-6)² = 1.12e-10. Gidney 2025 l.1190: 28·(1e-7)² < 1e-12 verified.
- ⌈33/7⌉ = 5 repetitions for the space-efficient split lookup: l.691 verified.
- Ledger §6b: 1.1e10 Toffolis, "about 1.1 expected faulty CCZ" at 1e-10. The 1.1e10 is from `scripts/noise/noise_counts.py` (N_T / 7), not from the kernel VM run.
- Context: ECC is unaffected (0.01 to 0.05 expected faulty states).

### PA-07 (CORRECTED)
- l.177 quote verified. The 1 ms cycle is an explicit, labelled assumption.
- l.175 in context: "the present experimental approach is limited by time-inefficient usage of laser power, where a continuous-wave laser is actively used with only a 0.1% duty cycle (~200 ns gate operations separated by idle periods of ≳200 µs)". This describes current experiments. It is not a gate spacing the paper adopts, so "conflicts with the paper's own number" overstates. The paper also names shorter-depth interleaved schedules (l.534).
- What does hold: at today's cadence, 20-24 layers give 4-5 ms, consistent with the paper's own "several ms" for current systems. And the paper's route to thousands of qubits (rastering the beam during the idle gaps, l.175) uses the same gaps that a 1 ms cycle must shrink. That tension is real and unaddressed.
- `sensitivity_model.out`: the 8.72x and 20.6x are multiples of the 97-day claim, on a model baseline of 2.85x. Transport alone is x3.06 (100 µs) and x7.23 (300 µs). The model is for the time-efficient design (47.4 s per lookup-addition baseline), dated 2026-09-27, and is not the compiled 186.9 s kernel.
- Thresholds verified: 5.81e3 ns transport, 3.9e4 concurrent gates, 3.25e6 ns decoder latency (10% gap growth).

### PA-08 (CORRECTED)
- "reaction" and "latency" do not occur in main.tex (grep). l.509, 547, 576 verified. Cross "about 10x slower" is at l.1150.
- The quantification charges a reaction wait at every PPM. Pauli byproducts only flip signs and need no wait. The Clifford (CZ) feed-forward that changes later operators occurs once per Toffoli. Per Toffoli (balanced RSA, 133 ms): 1 ms +0.8%, 13 ms +10%, 100 ms +75%, against the reader's +7.5%, x2, x8.5.
- Our own model: decoder latency 10 ms gives 4.0/2.85 = x1.4, 30 ms x2.3 (time-efficient design).

### PA-09 (CORRECTED)
- l.448, l.196 footnote, l.452 quotes verified.
- "about 3e5 qubits" for O(|P| log³|P|): 460·log2(460)³ = 3.2e5, 460·ln(460)³ = 1.1e5. The constant is unknown, so the number carries no information.
- Follow-up `2607.28605` Table (l.1085-1117): a fixed canonical extractor for lp 3x5 [[1122,148,≤20]] "for fault-tolerantly measuring arbitrary logical operators", distance analytically certified, +495 qubits, +363 X-checks, +165 Z-checks, merged stabilizer weight 11. For the balanced processor this removes the per-operator design and the QDistRnd check. It is later work, it covers the 132-qubit canonical basis ("148(132)", l.1163), and bb18 and lp24 are not treated (grep for 5278, 1480: none).
- So the gap stands for the paper as published and for the space-efficient (bb18) design. For the balanced design it is closed by the authors' follow-up.

### PA-10 (CONFIRMED)
- l.213, l.536, l.626 quotes verified. Space table reproduced exactly by the reader's script.
- Nuance: the paper's noise model has no idle error, so measuring and reusing X ancillas before the Z half gives the same P_L. The uncosted item is the second readout and reset inside a 1 ms cycle (readout "100 µs to several ms", l.177).
- Repo evidence the reader did not cite: the LP24 extraction component is compiled and VM-admitted at a peak of 8,147 physical qubits (paper memory zone: 7,177), BB18 at 436 (paper: 367); `components/CainXu2026Codes/README.md`. That machine has 16 gate slots, so its timing is not comparable.
- Ledger H1 "+16k atoms" verified (§4).

### PA-11 (CORRECTED)
- l.450 quote verified. "logical weights 11 ... for bb18" against k = 10 and Table |P| = 9: real inconsistency.
- The "+1,200 qubits for mixed operators" extrapolation is contradicted for lp 3x5 by the follow-up extractor: arbitrary operators including Y-type in 495 qubits + 363 X-checks (858 in the paper's one-basis count) against 1,273 counted. For bb18 there is no evidence either way.
- l.515 quote verified. Follow-up l.231 and l.1621-1626: transistor code 1,749 qubits for the 1,122-qubit block. The "+300-500" scaling to bb18 is the reader's guess.

### PA-12 (CONFIRMED)
- l.450, l.224, bbl "In preparation" verified. Follow-up: "[[4350, 1224(1200)]]", 4 seed gadgets (l.396, l.1163).
- (7−3)²·75 = 1,200 and (7−3)²·91 = 1,456 match the paper's own k lower bounds (l.352, l.368). Fig. 3 needs 1,200 / 1,399 / 1,450. Margins 0, 57, 6.
- Follow-up seed gadgets for lp20: 231-293 qubits and 100-104 vertex checks, below the paper's (342, 200).

### PA-13 (CONFIRMED, MODEL)
- l.520 quote verified. Five blocks, three hold outputs (l.563). 12/(10·13.33) = 9.0%.

### PA-14 (CONFIRMED)
- l.576: six PPMs; l.570: "three P'Z'' measurements"; l.583: 4β. One A_f in the operation zone (39 + 20).
- 15 and 9.06 give 12.03 tau_s (+20%).

### PA-15 (CONFIRMED)
- l.721, l.733 quotes verified; Gidney 2025 l.1166, 1195, 1203, 1211 verified.
- Sensitivity arithmetic reproduced. Fig. 3c: ECC (1) 1,200 qubits 9.0e7; (2) 1,450 qubits 7.0e7.
- Small omission: balanced ECC lookups are also split (⌈256/116⌉ = 3), so its Toffoli count rises by about 20%.

### PA-16 (CORRECTED)
- l.755, l.753, l.439, l.228, l.230, l.778, l.780 quotes verified. `2607.28605` l.229 verified (2x single-body, 3x two-body, 66 logical qubits of lp 3x5).
- Notes error: "The total overhead can exceed ≈10x the memory cost" (`2510.08523` l.695) is about low-rate schemes on the gross code, not the high-rate scheme. It should not be cited against the high-rate benchmark.
- "Space model reproduced at 105k": the reader's model gives 105.2k for gamma = 1 and 2 and 122k for gamma = 3. The paper gives 102k, −4k, +28k. Neither the central value nor the sensitivities match, so the model is not reproduced. Ledger §4 has 105,408 from `space_ledger.py`, also not 102k.
- "factory and surgery never overlap" is consistent with the paper's own serial time model (l.770), so it is a design choice, not a contradiction.
- Ledger numbers: 11.2x is the current kernel (186.9 s; `Resource/System/README.md`), compiled, VM replay count-only, with parallel same-block surgery granted. x14.7 was measured on the older 462.3 s kernel (`sw/g35_bser`), not on the current one. "Sure gap" 1.12x / 1.94x / 3.1x are from `paper_floor.py` (model).
- Same README: the count-only VM reports a peak of 72,582,860 physical qubits, 38,294,070 parallel gates and 6,983 decoders for that kernel, against a 102k-qubit claim. In checked mode the VM still refuses the schedule (`LOOP_BORROW_OVERLAP`, ledger §6).

### PA-17 (CONFIRMED)
- l.526-531, l.192, l.518, l.157, l.175 verified.

### PA-18 (CONFIRMED)
- Fig. 3b label verified: "Ref. [34]: ≈6,144 log. qubits, 5.3 × 10⁹ Toff. gates". Gidney–Ekerå: 2.7 (billions, "Toffoli+T/2 Count") and 6200.
- 68,000 (figure) vs 67,000 (l.780) verified. 43·(2·20/3) with a d ≤ 18 processor verified (figure prints 4.3e4). k_p − 1 vs k_p − 3 verified (l.691, 697, 699).

### PA-19 (CORRECTED)
- Machine caps verified: qubits 1e12, max_parallel_gates 1e12, decoders 1e12, factories 1160.
- The kernel VM replay is count-only (`Resource/System/README.md`: "it does not check them against the machine's capacities").
- Not true that nothing exists for the small machines: `components/CainXu2026Codes` holds LP24 and BB18 syndrome-extraction components, compiled by the native OCaml compiler and admitted by the independent VM under an 11,033-qubit machine (16 gate slots, 4 decoders). `OCAML_RESOURCE_STATUS.md` l.162: "paper-specific memory–processor transfer/bridge surgery and full workload composition remain missing". So: components yes, any balanced or space-efficient workload no.

## Things the reader missed

1. Factory blocks dominate the error budget at the RSA operating point by the paper's own fits (PA-02 table). The memory-only approximation is acceptable for ECC on lp20 and wrong by about 10x for RSA on lp24.
2. The 90% criterion is applied to Gidney's all-shots Toffoli count. Per shot, memory-only p is 0.083% (balanced RSA). With idle processor and factory blocks it is back to 0.070%. The two effects roughly cancel.
3. The follow-up's fixed extractor for the lp 3x5 processor (495 + 363, arbitrary operators, certified) closes PA-09 and reverses PA-11 for the balanced design, at the cost of merged check weight 11 and a 132-qubit canonical processor (the lookup formulas use k_p = 148).
4. Cross et al.'s balance point is at this paper's headline p. The stronger criticism is that the paper's own benchmark ran 15 rounds on a d ≤ 18 code and the cost model then charges 13.3 rounds for both processors.
5. l.175's scaling argument (raster the beam through the idle gaps) and the 1 ms cycle pull in opposite directions.
6. The "10,000 qubit" title point, assembled: ECC-256 compilation (1), space-efficient, lp20, 9,739 qubits, 1,000 days at a 1 ms cycle, p about 0.062%, zero spare addressable logical qubits (1,200 of 1,200). The paper never states these together.
7. Repo evidence relevant to space: LP24 extraction 8,147 qubits against 7,177; LP24 has 1,911 checks per basis against the 1,899 in the footprint formula; the count-only kernel envelope is 72.6 M qubits.
8. Competing interests (l.787): the authors are shareholders and most are employees of Oratomic. Relevant when weighing "in preparation" references authored by "Caltech & Oratomic".

## Not confirmed by me
- The 50/50 RSA split against our Gidney 2025 program.
- p_T ≈ 1e-6 and "fewer than two attempts" (sahay2025fold, arXiv 2509.05212, not in Library/).
- The d = 7 surface-code rate (ismail2025transversal) and the injection ancilla size (zhang2025constant).
- Why Fig. 3b says 5.3e9 for the Gidney–Ekerå circuit.
- How the paper reaches 102,000 / +28,000 / −4,000.
- What makes up the 8,147-qubit LP24 component peak.
