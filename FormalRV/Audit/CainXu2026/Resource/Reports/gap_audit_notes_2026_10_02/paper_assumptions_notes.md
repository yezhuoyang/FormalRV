# Cain–Xu 2026 (arXiv 2603.28627): hidden, unproved and optimistic assumptions

Dimension `paper_assumptions`. Read-only audit, 2026-10-02.

Sources read in full: `Library/2603.28627/source/main.tex` (791 lines), `figure_2.pdf`, `figure_3.pdf`,
`figure_4.pdf`, `main.bbl`. Cited papers checked in `Library/`: 2407.18393 (Cross et al.), 2510.08523
(Zheng–Jiang–Xu high-rate surgery), 2607.28605 (canonical LP codes; the follow-up of the paper's
"in preparation" ref. `zheng2026high`), 2505.15917 (Gidney 2025), 1905.09749 (Gidney–Ekerå).
All arithmetic below is in `paper_assumptions_calc.py` (same folder, runs in under a second).

Evidence labels: PAPER_TEXT = a quote or a number recomputed from the paper's own formulas;
MODEL = my first-principles estimate (not compiled, not VM-checked); UNCONFIRMED = could not be checked.
Nothing in this file is PROVED, COMPILED or VM-ADMITTED by me. Where a prior scratch ledger of ours
has a compiled number I cite it as "prior scratch claim, not re-run".

Owner labels: AUTHOR = the paper omits, assumes or mis-accounts; OURS = our side; OPEN = cannot be attributed.

## 0. What the paper actually claims (reproduced)

| Claim | Paper | Reproduced from its formulas | Match |
|---|---|---|---|
| RSA-2048 balanced, 13,255 qubits | 1.0e4 days (Fig. 3b) | 6.5e9 × 10 × (2·20/3) ms = 10,031 d | yes |
| RSA-2048 space-efficient, 11,033 qubits | 4.3e4 days (Fig. 3b; macro l.79 says 4e4) | 6.5e9 × 43 × 13.33 ms = 43,133 d | yes, but only with d = 20; the bb18 processor has d ≤ 18 (τ_s = 12 → 38,819 d) |
| ECC-256 balanced, 11,961 qubits | 264 d (l.83) | 9.0e7 × 19 × 13.33 ms = 263.9 d | yes |
| ECC-256 space-efficient, 9,739 qubits | 1.0e3 d (Fig. 3c) | 9.0e7 × 72 × 13.33 ms = 1,000 d | yes (the unused macro l.82 says "1 year") |
| Space table (l.612-618) | 9,739 / 11,033 / 11,961 / 13,255 | N = n + ⌊(n−k)/2⌋; resource = 5·367 + 10·73 = 2,565; N_a = Σ(qubits + X-checks) of one A_m, one A_p, one A_f | exact |
| lp24 P_L at p = 0.1% | "≲ 1e-11" (l.370) | back-solved from the Fig. 3a box at p = 0.093%: 4.2e-12, so 9.9e-12 at 0.1% with slope 12 | yes |

So the headline numbers are internally reproducible. The gaps are in what the formulas leave out.

Two facts that the abstract does not carry:

1. **RSA-2048 on 11k–13k qubits takes 27 to 118 years** (1.0e4 and 4.3e4 days) at a 1 ms cycle. The
   "97 days" figure belongs to the 102,000-qubit time-efficient design, for which the paper says
   "Our goal is not to specify concrete circuits or instruction sets" (l.755).
2. **RSA-2048 does not run at p = 0.1% in the paper's own model.** Fig. 3a's legend needs lp24 at
   p = 0.065% to cover the RSA-2048 point. The text says only "RSA and DH-2048 require slightly reduced
   physical error rates" (l.224).

## 1. Error-budget assumptions

### E1. The whole error budget is the idle memory block (AUTHOR, PAPER_TEXT + MODEL)

- l.209: "Numerical simulations indicate that the logical error rates of the surgery gadgets are within an
  order of magnitude of the processor and factory code ... Therefore, we take the memory zone error rate
  as an approximation for the total architecture error rate."
- l.224: `n_Toff = log(0.9)/[τ_toff log(1−P_L)]`, "P_L is the extrapolated block error rate per cycle of
  the memory code".
- Not in the budget: the processor block (≲ 1e-11 per cycle, l.323, the same size as the memory term), up
  to five bb18 factory blocks (≲ 1e-11 each, l.381), the merged surgery code that is active in every
  cycle (the runtime assumes back-to-back PPMs) at "within an order of magnitude" i.e. up to 1e-10, the
  PPM outcome (time-like) error, the CCZ states, the d = 7 cultivation patches.
- "Within an order of magnitude" above a term of equal size is a factor 2–10 on the total rate.
- Sensitivity (MODEL, balanced RSA, 8.67e11 cycles, Gidney's 9.2 expected shots):

| Total rate / memory rate | Failures per shot at p = 0.1% | Shot survival | Runtime factor |
|---|---|---|---|
| 1 (paper) | 0.94 | 0.39 | 2.6 |
| 2 | 1.87 | 0.15 | 6.5 |
| 5 | 4.7 | 0.009 | 108 |
| 10 | 9.4 | 8.6e-5 | 1.2e4 |

  Keeping the 90% criterion instead needs p lower by 2^(−1/12) … 10^(−1/10): 6% to 21% below the already
  reduced 0.065%, i.e. p ≈ 0.052–0.061%.

### E2. RSA-2048 needs p ≈ 0.06–0.07%, not 0.1% (AUTHOR, PAPER_TEXT)

- Fig. 3a legend: "lp24 p = 0.065%" is the only box that contains "RSA-2048 Ref. [18]".
- Recomputed with slope 12 (calc script): balanced (10 τ_s) p ≤ 0.069%; Fig. 3a's own τ = 19 τ_s
  p ≤ 0.066%; space-efficient (43 τ_s) p ≤ 0.061%. The space-efficient point is never stated.
- The 9,739-qubit "10,000" headline is space-efficient ECC with lp20. The paper states p = 0.070% only
  for the balanced design (l.224). Space-efficient is 72/19 = 3.8× more cycles on a slope-10 code:
  p ≈ 0.070% × 3.79^(−1/10) = 0.061% (MODEL).
- At p = 0.1% and memory error alone, space-efficient RSA expects 37 block failures (4.0 per shot).
- In the paper's favour: Gidney 2025's 6.5e9 is "expected Toffolis per factoring (not per shot)"
  (`Library/2505.15917/source/main.tex:1125`) over 9.2 shots (l.1216). Asking for 90% over all shots is
  stricter than needed; allowing 50% per-factoring loss moves p from 0.065% to about 0.076%. Still not 0.1%.

### E3. The lp24/lp20 error rates are a 4–5 decade extrapolation from one data point (AUTHOR, PAPER_TEXT + MODEL)

- Fig. 2 caption (l.185): "the fitted values of b for lp20 and lp24 are larger than d/2 ... To be
  conservative, we therefore fit the form y = a x^{d/2} from the smallest physical error rate".
- Fig. 2a (read from the PDF): the lowest lp24 point is at p ≈ 0.25%, P_L ≈ 6e-7, with an error bar of
  roughly ×3. The operating point 0.065–0.1% is 2.5–4× lower in p and 4–7 decades lower in P_L.
- Hidden assumptions inside "slope = d/2":
  - d is only an upper bound everywhere ("≤ 24", BP-OSD search, l.307). Table l.472 gives the lp24 merged
    code "≤ 22".
  - Circuit-level distance equals code distance. The syndrome circuit is a generic edge colouring
    (l.534, "primarily for ease of simulation"); hook errors are not analysed.
  - BP-LSD (not a minimum-weight decoder) attains the full d/2 slope.
  - The one code that was simulated into the low-p regime, lp16, fits b = 7.1 ± 0.4, below d/2 = 8
    (l.185). The same ratio on lp24 gives slope 10.65.
- Sensitivity (MODEL, single point 6e-7 at 0.25%):

| Slope | P_L at 0.1% | P_L at 0.065% | vs paper |
|---|---|---|---|
| 12 (paper) | 1.0e-11 | 5.7e-14 | 1 |
| 11 (d = 22) | 2.5e-11 | 2.2e-13 | ×2.5 / ×3.8 |
| 10.65 (lp16 ratio) | 3.5e-11 | 3.5e-13 | ×3.5 / ×6.2 |
| 10 | 6.3e-11 | 8.5e-13 | ×6 / ×15 |

- The memory experiment is d/2 cycles, X basis only (l.539: "consisting of d/2 stabilizer measurement
  cycles ... initialized in the |+>^k state ... Logical observables are defined by the logical X
  operators"). Z-basis failures are not in P_L (≈ ×2 if symmetric), and a 12-cycle experiment with
  noiseless boundaries is used for a 1e12-cycle run under windowed decoding that is never tested.

### E4. Noise model has no idle, transport, single-qubit, loss or leakage errors (AUTHOR, PAPER_TEXT)

- l.526-531: only CNOT, preparation and measurement depolarizing at rate p.
- l.192: "a hardware-realistic error model with >50% of errors due to heralded atom loss and biased Pauli
  noise could effectively lower p by a factor of two" – loss is used only as a bonus. l.518 repeats it to
  call d_s = 7 "likely conservative".
- Costs of loss that are not modelled: replacing lost data atoms inside a live block, loss-detection
  readout, the reservoir zone (drawn in Fig. 1a, l.157, but absent from the space table l.612-618),
  reload time.
- Idle error is not negligible once the cycle is slower than 1 ms (T1) or contains ~20 move steps;
  not quantified by the paper. MODEL: unquantified here; flagged OPEN for magnitude.

### E5. Surgery fault tolerance rests on one small simulation far from the operating point (AUTHOR, PAPER_TEXT)

- l.452: "With τ_s = 15 ≈ 2d/3, the surgery error rates are within an order of magnitude of the bb18
  block failure rate at idling ... We expect similar behavior for the larger gadgets ... and leave
  detailed simulations to future work."
- Only the bb18 processor gadget (189 ancilla qubits) is simulated. Fig. 4b has surgery points only at
  p = 0.4%–0.7% (ratio surgery/idle ≈ 9–15×). Nothing at or near 0.1%.
- 15 rounds is not 2d/3 for bb18 (d ≤ 18 gives 12). The benchmark used 25% more rounds than the cost model.
- Never simulated: the lp20 processor gadget (813 qubits, weight-460 operator), the memory gadgets, any
  joint memory–processor or processor–factory PPM with a bridge, any Y-type or mixed operator.
- Distances of merged codes are QDistRnd upper bounds (l.452, Table l.466 "≤").

### E6. 2d/3 rounds is not what Cross et al. establish (AUTHOR, PAPER_TEXT + MODEL)

- l.211: "a single surgery cycle consisting of 2d/3 stabilizer measurement cycles, chosen to minimize the
  total logical error rate (see Ref. [cross2024improved] ...)".
- `Library/2407.18393` proves fault distance d only "whenever it is constructed with at least R ≥ d
  rounds" (l.736, l.847). Its numerics (l.1147) are for the [[144,12,12]] gross code at one error rate:
  "these probabilities are about the same at seven rounds, although this crossover point will depend on
  the physical error rate. In this experiment the physical error rate was 0.001."
- With R = 2d/3 the time-like (measurement-outcome) fault distance is about 13, the space-like one 20.
  If the two are balanced where the paper simulated (p ≈ 0.4%), then at lower p the time-like term falls
  as p^6.7 and the space-like as p^10: the PPM outcome error exceeds the extrapolated block error by
  4^3.33 ≈ 100× at p = 0.1% and ≈ 430× at 0.065% (MODEL). The budget of E1 has no such term.
- The provable alternative R = d costs ×1.5 in every runtime. 2d/3 = 13.33 is also not an integer
  (14 rounds: +5%).
- Our prior ledger charges this as W1 ×1.78 (d = 24 rounds on LP24 vs 13.3), author-owned (prior scratch
  claim, `te/GAP_LEDGER.md` §3).

### E7. CCZ-state errors are outside the 90% budget (AUTHOR, PAPER_TEXT + MODEL)

- l.513: "p^L_CCZ ≈ 28(2 p_T)^2"; l.518: "p_T ≈ 1e-6 at physical error rates of 0.1%"; so 1.12e-10.
- Expected faulty CCZ states at p = 0.1%:

| Case | Toffolis | Faulty CCZ (total) | Per shot (9.2) |
|---|---|---|---|
| RSA balanced | 6.5e9 | 0.73 | 0.08 |
| RSA space-efficient (lookups repeated ⌈33/7⌉ = 5×, l.689-691) | 1.95e10 | 2.2 | 0.24 |
| ECC balanced | 9.0e7 | 0.01 | – |
| ECC space-efficient (lookups ×37) | 4.1e8 | 0.05 | – |
| RSA time-efficient, paper's 5.3e9 | 5.3e9 | 0.59 | 0.06 |

- So for RSA the magic-state term alone uses most or all of a 10% budget when read per factoring, and
  8–24% per shot. Gidney 2025 targets 28·(1e-7)² < 1e-12 for the same circuit
  (`Library/2505.15917/source/main.tex:1190`), 100× lower.
- Fair caveat: at the reduced p = 0.065% cultivation should improve (if p_T ∝ p³, p_CCZ ≈ 8e-12 and the
  balanced RSA term is 0.05). The paper gives no p_T(p) curve; `sahay2025fold` is not in `Library/`
  (UNCONFIRMED).
- The split-lookup compilation multiplies the Toffoli count (l.689: "this compilation increases the total
  Toffoli count"), which the error budget also ignores.
- Prior scratch claim (not re-run): the compiled time-efficient program has ≈ 1.1e10 Toffolis, ≈ 1.2
  expected faulty CCZ (`te/GAP_LEDGER.md` §6b-6c).

### E8. Clifford noise inside the factory "neglected"; marginal error 2 p_T assumed (AUTHOR, PAPER_TEXT)

- l.511: "noise on the Clifford operations such as transversal CNOT gates can be neglected to good
  approximation". l.513: "the final marginal error rate for the T gate is approximately 2 p_T".
- 32 transversal CNOT layers and 8 parallel injections per batch on d ≤ 18 blocks; no simulation of the
  factory. The injection surgery distance is d_s = 7, at 2d_s/3 ≈ 5 rounds ("often minimizes", l.513).
- UNCONFIRMED quantitatively; the d = 7 surface-code rate "≲ 1e-6" is from `ismail2025transversal`
  (not in `Library/`).

## 2. Time assumptions

### T1. The 1 ms cycle is assumed, and conflicts with the paper's own duty-cycle number (AUTHOR, PAPER_TEXT + MODEL)

- l.177: "Recent work, which did not optimize for speed, required several ms per stabilizer measurement
  cycle ... albeit in a smaller system ... Here we assume a 1 ms stabilizer measurement cycle. Although
  realizing this in practice may require technological development, we anticipate that it can be achieved
  by ... leveraging the simple atomic motions inherited from the product structure of the codes".
- l.175: "~200 ns gate operations separated by idle periods of ≳ 200 µs".
- l.534: the simulated circuit "requires Δ_X + Δ_Z layers of CNOT gates"; the memory checks have weight
  10 (l.370), so 20 layers; merged codes have degree 12 (Table l.470), so up to 24.
- 20–24 layers × ≥ 200 µs = 4.0–4.8 ms before any readout (MODEL from the paper's two numbers). Runtime
  is linear in the cycle: every headline scales ×4–5 at today's move cadence.
- One basis of ancillas reused (S1 below) needs two readout+reset events per cycle; readout is
  "100 µs to several ms" (l.177).
- "product structure" motions apply to the idle LP code. The surgery ancilla systems are irregular
  graphs built per operator (l.437, l.448); their couplings have no product structure.
- Prior scratch claim (not re-run): in our machine model the 1 ms cycle holds only with ≤ ~6 µs transport
  per gate layer, ≥ ~39k concurrent two-qubit gates and ≤ ~3.3 ms decoder reaction;
  100 µs transport gives 8.7×, 300 µs gives 21× (`te/sensitivity_model.out`, `te/GAP_LEDGER.md` §5).

### T2. No decoding latency, reaction time or classical control anywhere (AUTHOR, PAPER_TEXT)

- The words "reaction" and "latency" do not occur in `main.tex`. "real-time" occurs once (l.448).
- The scheme is adaptive at every step: CCZ teleportation ends with "the corresponding CZ corrections"
  (l.576), which change the Pauli of every later PPM; T injection is "followed by local S corrections via
  teleportation of |Y> states" (l.509). The next gadget cannot be chosen before the previous outcome is
  decoded.
- Decoder used for all numbers: an ensemble of five BP-LSD instances, 100 serial BP iterations, LSD
  order 5 (l.547), run offline on a d/2-round experiment. No throughput number, no hardware count, no
  windowing. Cross et al. report "the BPOSD decoder for the merged code is about 10x slower than that of
  the gross code alone" (`Library/2407.18393` l.1151).
- Sensitivity (MODEL): a reaction wait of t_r per PPM adds t_r/13.3 ms. 1 ms: +7.5%; 13 ms: ×2; 100 ms: ×8.5.

### T3. Surgery gadgets must be designed and distance-checked in real time (AUTHOR, PAPER_TEXT)

- l.448: "the number of distinct ancilla systems scales as ... O(exp(k_p)) in the worst case for A_p ...
  this space saving comes at the cost of increased overhead in classical processing and control, as one
  must construct the distinct surgery gadgets in real-time and adaptively program the corresponding
  ancilla configurations."
- Footnote, l.196: "State-of-the-art, low-overhead constructions rely on randomized numerical subroutines
  that extensively estimate the fault distance of the protocol, a procedure that becomes computationally
  prohibitive for large code blocks."
- l.452: each reported gadget's distance was estimated with "at least 100,000 trials" of QDistRnd.
- Balanced RSA has 6.5e9 × 10 = 6.5e10 PPMs, one every 13.3 ms. The processor operators depend on earlier
  measurement outcomes, so they cannot all be precomputed. Either gadgets are used unverified, or the
  verification time enters the cycle. The paper costs neither.
- The provable construction needs |A| = O(|P| log³|P|) (l.437): for |P| = 460 that is ≈ 3e5 qubits against
  the 813 counted. The 813 is an instance found numerically.
- Possible repair exists but is not this paper: `Library/2607.28605` gives a fixed "canonical extractor"
  for lp 3×5 (+495 qubits, +363 X-checks, +165 Z-checks, merged stabilizer weight 11, l.1113-1117) with
  certified soundness, and for lp20 3×7 (+1800 qubits, weight 17). It covers lp20 codes only; lp24 and
  bb18 are absent.

### T4. No time for reconfiguration, ancilla preparation, detach, or block initialisation (AUTHOR, PAPER_TEXT)

- l.209: PPMs are implemented "by reconfiguring operation zone ancillary qubits to measure the chosen
  logical operators"; the time formula l.583 is `(4m_i + 4β_i + γ_i) τ_s` with nothing between PPMs.
- Steps 1 and 3 of the protocol (l.418-420: initialise Q', measure Q' and correct) have no time.
- l.596: "the processor code is initialized and measured transversally in the X basis for each
  computation unit" – preparing |+>^k on an LP block fault-tolerantly takes O(d) rounds; not counted.
  MODEL: +1.5 τ_s per unit; about +3.5% for k_add = 3 units, under 1% for the balanced RSA adder.

### T5. Four PPM cycles per Toffoli, while the stated subroutine has six PPMs (AUTHOR, PAPER_TEXT; magnitude OPEN)

- l.576: "performing three PPMs {Z_a Z_a', Z_b Z_b', Z_c Z_c'}, followed by three PPMs {X_a, X_b, X_c} and
  the corresponding CZ corrections". l.583 charges 4β_i. The paper never says how 6 becomes 4.
- The natural reading is that the three X measurements run in one cycle on three factory blocks. The
  operation zone is sized for exactly one A_f (N_a = 894 = 342+200 + 189+104 + 39+20), so that reading
  needs two more A_f (+118 qubits, small).
- If the X measurements are sequential: balanced RSA τ_toff = 0.5·15 + 0.5·9.06 = 12.0 τ_s (+20%).

### T6. Factory time neglected, but the five blocks cannot produce while they hold unconsumed states (AUTHOR, MODEL)

- l.520: "the time cost per CCZ state is 120/k_f = 12 < d_p. As such ... we will neglect the time cost for
  producing each CCZ state."
- The space count is exactly five bb18 blocks (l.626), three of which hold the ten output states (l.563).
  A new batch cannot start until those are consumed, unless three more blocks exist.
- Either +12 cycles per Toffoli (balanced RSA +9.0%, balanced ECC +4.7%, space-efficient +1–2%) or
  +3 × 367 = 1,101 qubits (+8%).
- The S-correction inside each of the 8 layers also needs a decoded outcome (T2).

### T7. Circuit composition is assumed, not taken from the cited circuits (AUTHOR, PAPER_TEXT + MODEL)

- l.211: adders and lookups "which we anticipate dominate the Toffoli counts".
- RSA (l.721): "approximately 50% of the Toffolis arise from lookups on roughly 6 address bits with
  word-size at most 33, and the remaining 50% ... from adders on at most 33 bits". Gidney 2025 at n = 2048
  uses w1 = 6, w3 = 3, w4 = 5, f = 33, ℓ = 21 (`Library/2505.15917/source/main.tex:1166`); 33 and 6 are
  its largest sizes (l.1195, l.1203), and it has phase-up operations as a third class (l.1211). The 50/50
  split is not derived. UNCONFIRMED against our audited Gidney 2025 program (not checked here).
- ECC (l.733): "based on compilations in [proos2003 ... gouzien2023] we assume the following split" –
  40/50/10 with 16 address bits. The Toffoli and qubit counts are taken from `babbush2026quantum`
  (bbl entry has no arXiv id; not in `Library/`), the structure from older papers.
- Sensitivity of the ECC split (MODEL): lookup share 5% / 10% / 20% / 30% gives space-efficient
  τ_toff = 46 / 72 / 126 / 179 τ_s; balanced stays 17–19. The 9,739-qubit runtime is ±75% on this guess.
- l.697 uses ⌈q_w/(k_p − 1)⌉ where l.691 and l.699 use k_p − 3 (internal inconsistency, harmless).

### T8. Time-efficient design: every load-bearing piece is cited, not constructed (AUTHOR, PAPER_TEXT)

- l.755: "Our goal is not to specify concrete circuits or instruction sets".
- l.753: "we assume logical gadgets capable of measuring many logically disjoint PPMs on high-rate codes
  in parallel". l.439: "we do not know such a construction yet that can measure an arbitrary set of
  logically non-overlapping logicals (including Y- and XZ-type) for any code with a guaranteed low
  overhead".
- Evidence cited (l.228): "demonstrated comparable performance to an idling code block in numerical
  benchmarks on ≈ 10 PPMs". In `Library/2510.08523` that benchmark is the [[144,12,12]] gross code,
  measuring 3, 7 and 11 logicals, "excluding idling errors", "averaged per logical qubit over 3 code
  cycles" (l.736); "The total overhead can exceed ≈ 10× the memory cost when t approaches ... k = 12"
  (l.695). The "hundreds" are on a [[1125,245,≤10]] code (l.137), d ≤ 10, with no circuit-level run.
  Target here: 1,160 two-body cross-block PPMs at d ≈ 20.
- γ = 2 (l.778) is taken from X-or-Z single-type measurements on d ~ 10 codes. The follow-up
  `Library/2607.28605` l.229: on lp 3×5 "arbitrary parallel single-body (respectively, two-body) PPMs
  across 66 logical qubits require ancillas only about 2× (respectively, 3×) the size of the data block".
  The teleportation layer is two-body, so γ = 3 is the constructed value: the paper's own upper range,
  102,000 + 28,000 = 130,000 qubits (l.780).
- Codes: "codes in upcoming work [caltech2026codeatlas], which have 20%–30% encoding rates and maintain
  the required distance" (l.230); bbl: "In preparation". No parameters, no error rates. No success
  probability is stated for any time-efficient point.
- l.751: "we expect that the speedup between the ripple-carry and carry-lookahead adder is a reasonable
  proxy for the speedup of the full circuit"; log-depth lookups are cited (`zhu2024unified`) and never
  costed in qubits or Toffolis. l.760: Clifford cost "we neglect it". l.766: "d is taken to be 20".
  l.778: "We further assume that the ancilla cost for injecting |T> states during distillation does not
  exceed this bound."
- Space model reproduced (MODEL): processor 36.8k + factory 26.1k + surface 42.3k = 105.2k at γ ≤ 2,
  because the operation zone (46.4k at γ = 2) is assumed to fit inside qubits "freed up after the
  distillation factory terminates" (l.778). So factory and surgery never overlap, while the time model
  starts the next batch "As soon as the produced CCZ states are fully consumed" (l.770).
- Fig. 3b labels the Gidney–Ekerå circuit "≈ 6,144 log. qubits, 5.3e9 Toff. gates". Gidney–Ekerå state
  2.7 billion and 6,200 (`Library/1905.09749/source/main.tex:216, 301`). The factor 2 is unexplained in
  the paper (UNCONFIRMED origin).
- Fig. 3b says "≈ 68,000 qubits" for P = 100; l.780 says 67,000.
- Prior scratch claims (not re-run): sure gap ≥ 1.12× to 3.1× from the paper's own accounting; our
  compiled kernel 186.9 s per lookup-addition = 11.2× the claim; ×14.7 more if parallel same-block
  surgery is withheld; CLA ancilla undercount n − 2 lg n = 2,026 vs 4,073 (`te/GAP_LEDGER.md` §2-§5).

### T9. Expected-shots and the 90% criterion are not folded into runtime (AUTHOR, minor)

- Runtime = Toffolis × τ_toff with no 1/0.9 retry factor (+11%) and no lost-shot factor from E1/E7.

## 3. Space assumptions

### S1. One basis of check ancillas, but the simulated circuit keeps both (AUTHOR, PAPER_TEXT + MODEL)

- l.213: "one basis (X or Z) of ancilla qubits ... by assuming that the X- and Z-stabilizers are measured
  sequentially." l.536: "First, the X-type ancillas are initialized ... Next, the Z-type ancillas are
  initialized ... Finally, all ancillas are measured and reset." All ancillas are alive at once in the
  circuit that produced P_L.
- Counting both bases (n + (n−k) per code, qubits + X + Z checks per ancilla system):

| Design | Paper | Both bases | Ratio |
|---|---|---|---|
| space-efficient, lp20 | 9,739 | 12,505 | 1.28 |
| space-efficient, lp24 | 11,033 | 14,149 | 1.28 |
| balanced, lp20 | 11,961 | 15,366 | 1.28 |
| balanced, lp24 | 13,255 | 17,010 | 1.28 |

- Reusing one set instead needs a mid-cycle readout and reset (cycle time, T1) and gives a different
  circuit from the one simulated. l.626 goes further: "code stabilizers can be measured in smaller
  batches, reducing the qubit overhead but increasing idling times" – idle noise is not in the model (E4).
- N ≃ n + ⌊(n−k)/2⌋ also undercounts slightly: LP codes have redundant checks (lp24 has 3·7·91 = 1,911
  checks per basis, not 1,899). Negligible.

### S2. The operation zone is sized from the largest of 1e5 random X-type samples (AUTHOR, PAPER_TEXT + MODEL)

- l.450: "Each operator is selected as the maximum-physical-weight example among 10^5 randomly sampled
  logical multi-qubit X operators, with logical (resp. physical) weights 11 (resp. 104) for bb18, and
  69 (resp. 460) for lp20".
- A sampled maximum is not a worst case, and Pauli-based computation produces Y-type and mixed operators
  whose support is the union of an X part and a Z part. l.454: "the same constructions readily extend to
  other logical types (e.g., Y)" – no size is given.
- MODEL: at 1.77 ancilla qubits and 1 check per unit of physical weight (813/460), a mixed operator of
  weight ~900 needs ≈ 2,500 against 1,273: about +1,200 qubits (+9% of 13,255).
- Internal inconsistency: bb18 has k = 10, so "logical weight 11" (l.450) is impossible; Table l.476 says
  |P| = 9.
- "note that here we do not include ancilla qubits for the bridge systems, which are subleading" (l.448);
  two bridges of ≥ d qubits and d−1 checks each: ≈ +80, negligible.

### S3. Factory injection ancillas are "neglected" (AUTHOR, PAPER_TEXT + MODEL)

- l.515: "the surgery ancilla is typically much smaller ... so we neglect it here and do not include it
  into the space cost of the operation zone. This can also be justified if we can pipeline the surgery
  operations across the full architecture".
- The operation zone is one A_m + one A_p + one A_f, used back to back by the computation (the runtime
  assumes no gaps). There is nothing to lend unless the computation pauses.
- Stated size Õ(k_f d_s) (l.513): ≥ 70 qubits before log factors and checks. The constructed protocol in
  `Library/2607.28605` (l.231, l.1621-1626) injects into lp 3×5 "using primarily a helper (transistor)
  code comparable in size to the data block" ([[1749,68]] for an n = 1122 block). Scaled to bb18 this is
  a few hundred qubits (+2–4%). MODEL.
- |Y> states for the S corrections: "prepared using a subset of the patches used for cultivation" (l.509);
  retry copies "without exceeding the maximum space cost after growth" (l.520). Exactly 10 patches are
  counted. Plausible, not shown.

### S4. Low-weight memory basis comes from unpublished work and covers fewer qubits than the capacity quoted (AUTHOR, PAPER_TEXT)

- l.450: "Upcoming work [zheng2026high] provides an algebraic construction of a low-weight basis for LP
  codes, in which the 1,220 (resp. 1,476) logical qubits in lp20 (resp. lp24) have physical weight at most
  200 (resp. 224) ... requires only 112 (resp. 144) distinct surgery gadgets". bbl: "In preparation".
- l.224 quotes capacities "≤ 1224 and ≤ 1480".
- The follow-up in `Library/2607.28605` writes the codes as "[[1122, 148(132)]]" and "[[4350, 1224(1200)]]"
  (l.1163): its canonical basis has 132 and 1,200 qubits, and it needs "only 4 seed surgery gadgets" for
  lp20 (l.396), not 112. It does not treat lp24 at all (no match for 5278 or 1480).
- With (n_A − r_A)²·ℓ addressable qubits: lp20 1,200 (ECC compilation (1) needs 1,200: zero slack);
  lp24 4²·91 = 1,456 (Gidney 2025 needs 1,399; ECC (2) needs 1,450). Capacity survives, margins are 0–57.
- The memory gadget sizes are supported for lp20 (follow-up: +231 to +293 qubits, +131 to +190 X-checks
  per seed gadget, l.4641-4654, against the paper's 342/200). lp24's (364, 208, 157) is UNCONFIRMED.

### S5. Reservoir, reload and control are outside the count (AUTHOR, PAPER_TEXT)

- Fig. 1a caption (l.157): "Also included is a zone for an atomic reservoir and reloading". The space
  table has four zones. "10,000 reconfigurable atomic qubits" is data + one-basis ancillas only.
- l.175: entangling gates "have thus far been realized only on regions of a few hundred qubits ...
  increasing laser power could directly enable operation on thousands". The memory block alone needs
  ~5,278 × 10 CNOTs per cycle in parallel with processor surgery.

## 4. Cited constructions: does the citation deliver?

| Paper statement | Cited source | What the source provides | Verdict |
|---|---|---|---|
| 2d/3 rounds "see Ref. cross2024improved" (l.211) | `Library/2407.18393` | Proof for R ≥ d; numerics: balance at 7 rounds for gross d = 12 at p = 1e-3 only | Not delivered at these codes or error rates |
| Parallel surgery "comparable performance to an idling code block ... on ≈ 10 PPMs" (l.228) | `Library/2510.08523` | Gross code, ≤ 11 logicals, no idle noise, 3 cycles | Delivered only at n = 144, d = 12 |
| "hundreds of parallel PPMs on related code families" (l.228) | same | [[1125,245,≤10]], no circuit-level simulation | Construction only, d ≤ 10 |
| γ ≈ 1–2 (l.778) | same | single-type X or Z | Two-body needs ≈ 3× (`2607.28605` l.229) |
| Low-weight basis 1,220 / 1,476; 112 / 144 gadgets (l.450) | "In preparation" | Follow-up `2607.28605`: 1,200 for lp20, 4 seed gadgets, no lp24 | Numbers differ; lp24 unconfirmed |
| Codes at 20–30% rate for the time-efficient design (l.230, l.758) | "In preparation" | nothing | Unverifiable |
| 28 p² for 8T-to-CCZ (l.513) | litinski2019magic | not in `Library/`; Gidney 2025 quotes the same 28p² | Consistent |
| p_T ≈ 1e-6, < 2 attempts, 4 cycles (l.518-520) | sahay2025fold | not in `Library/` | UNCONFIRMED |
| d = 7 surface patch ≲ 1e-6 (l.518) | ismail2025transversal | not in `Library/` | UNCONFIRMED |
| Injection ancilla Õ(k_f d_s) (l.513) | zhang2025constant | not in `Library/` | UNCONFIRMED; follow-up needs a block-sized helper |
| RSA 6.5e9 Toffolis, 1,399 qubits (Fig. 3) | `Library/2505.15917` | "expected Toffolis per factoring (not per shot)", 9.2 shots | Correct; the paper's 90% criterion is stricter than needed |
| GE2019 "5.3e9 Toff., ≈ 6,144 qubits" (Fig. 3b) | `Library/1905.09749` | 2.7e9 and 6,200 | Factor 2 unexplained |
| Bridge "as few as d qubits and d−1 checks" (l.441) | swaroop2024universal (`2410.03628`) | not checked | UNCONFIRMED (negligible size) |

## 5. Combined sensitivity (MODEL; factors are not all independent)

Balanced RSA-2048, paper 1.0e4 days / 13,255 qubits / p ≈ 0.069%:

| Assumption relaxed | Time | Space | Error |
|---|---|---|---|
| cycle 1 ms → 4–5 ms (paper's own 200 µs × 20–24 layers) | ×4–5 | – | idle noise appears |
| R = d instead of 2d/3 | ×1.5 | – | removes the ×100–430 time-like excess |
| reaction 1 ms / 13 ms per PPM | ×1.075 / ×2 | decoders | – |
| 6 PPMs per Toffoli | ×1.2 | – | – |
| factory not overlappable | ×1.09 | or +1,101 | – |
| both check bases | – | ×1.28 | – |
| mixed-type processor operators | – | +~1,200 | – |
| injection helper | – | +~300–500 | – |
| total error 2–10× memory term | shots ×2.6–1e4 at 0.1% | – | or p → 0.052–0.061% |
| slope 11 or 10.65 instead of 12 | – | – | P_L ×2.5–6 |

A conservative product of the time rows (4 × 1.5 × 1.075 × 1.2 × 1.09) is ≈ 8.4×: about 8e4 days for
balanced RSA. Space with S1–S3: about 17,000–19,000 qubits. These are estimates, not compiled results.

## 6. Attribution notes

- Everything in sections 1–4 is AUTHOR unless marked. None of it depends on our compiler.
- OURS: the audit programs compile only the time-efficient RSA point; the balanced and space-efficient
  points (the "10,000 qubit" headline) have no compiled or VM result in what I read, so E1–E7, T1–T7 and
  S1–S4 for those points stand at PAPER_TEXT/MODEL level only.
- OURS: `Resource/System/CainXu2026.machine` grants 1e12 qubits, gates and decoders, so the VM run under
  it does not test the 13k/102k space claims.
- OPEN: magnitude of idle/transport/loss noise (E4); the 6-vs-4 PPM question (T5); the origin of 5.3e9.
