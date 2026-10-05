# RESOURCE LEDGER — do our proved resource theorems match the papers?

**Measured 2026-08-26.** Every number below was computed in this session. Nothing is quoted from a
handoff, a header, or a prior report; where a previously-circulated figure turned out to be wrong I
say so under **Retractions** at the end.

Two commands generate everything:

```
lake env lean --run scripts/probes/LedgerEvalAtPaper.lean <file.prog> <unit> k=v ... --keys toffoli
python scripts/surveys/ledger_run_arbiters.py [--ge2021 | --gidney2025 | --draper]
```

`LedgerEvalAtPaper.lean` evaluates the **parsed `resource` expression** — the same `SpecBlock` the
77 `*_R_count_parsed_holds` theorems are about — at a chosen point, through `parseChecked` (the
door `prog_def` uses) at fuel 64 (the fuel every `specCostOK` in the three `Audit/*/ResourceProof`
files is stated at), and reports whether the value is fuel-stable. Its ℚ evaluator is a **byte copy**
of `scripts/lean_checks/ProbeSpecPreflight.lean:67-270`, the shadow of `SExpr.evalF` that file calibrates with
`--controls` against every welded column.

---

## ★ WHICH KEYS CAN BE COMPARED TO A PUBLISHED NUMBER AT ALL

`specCostOK` constrains **5 of 9** keys — `toffoli t clifford rot meas`. `depth`, `toffdepth`,
`width`, `ops` and `qubits` read as `True`, so any value written on those lines is a *declaration*,
not an obligation, and no row below treats one as proved.

Of those five, this is what each paper actually publishes:

| paper | toffoli | t | clifford | rot | meas | qubits (unconstrained) |
|---|---|---|---|---|---|---|
| **Gidney 2025** (2505.15917) | ✅ `tbl:logical-costs`, `tbl:subroutine-tallies` | ❌ | ❌ | ❌ | ❌ | ✅ `Qubits` column |
| **Gidney–Ekerå 2021** (1905.09749) | ✅ `tbl:comparison` "Toffoli+T/2", `anc/estimate_costs.py` | ❌ | ❌ | ❌ | ⚠ *depth only*, not a count | ✅ "Abstract Qubits" |
| **CainXu 2026** (2603.28627) | ⚠ per-primitive only; **no algorithm total of its own** | ❌ | ❌ | ❌ | ✅ per-primitive | ✅ per-primitive |
| **Draper** (quant-ph/0406142), CainXu's own arbiter | ✅ closed forms | ❌ | ✅ CNOTs + negations | ❌ | — | ✅ ancilla counts |

⚠ **Gidney 2025 has NO Clifford, T or measurement column anywhere.** Measured, not remembered:
`grep -ci clifford main.tex` → **6**, and all six are prose (figure captions at 1379/1413, a
comparison to Litinski at 1516, and phase-gradient prep at 1648/1649/1703). The paper's only T
figure is "the first 11 qubits … 159 T gates" for phase-gradient preparation (main.tex:1660), and
the paper explicitly *ignores* that in its cost estimates. **Our clifford / t / meas / rot columns
for Gidney 2025 are INTERNAL CONSISTENCY only — the elaborated circuit prices to our own resource
line — and must never be described as paper agreement.**

⚠ **A Toffoli is priced at 7 T in this tree** (`xCtrlCost 2` = `t 7, toff 1`). Measured on the
GE2021 top line at RSA-2048: `t = 19,312,824,026` and `7 × toffoli = 7 × 2,758,974,004 =
19,312,818,028`, the 5,998 remainder being the exponent-readout `tIdealRead` terms. A paper
counting 4 T per Toffoli (measurement-based / temporary-AND) differs **by construction**. Every row
below compares the shared key, `toffoli`, and never a converted T count.

---

## HEADLINE ROWS

| # | quantity | OURS | PAPER | ratio | shape | rung | verdict |
|---|---|---|---|---|---|---|---|
| 1 | GE2021 total Toffoli, RSA-2048, at the script's own optimum | **2,758,974,004** | 2,698,295,530 (`ec.eh_rsa(2048,1e-3)`); published table says **2.7** billion (1905.09749 tbl:comparison) | **1.0225** | FLAT→1 in *n*; DRIFTS in `pieceCount` | **2 wrong variant** | **AGREES** (2.2% high, from a runway-padding variant) |
| 2 | GE2021 lookup-addition **count**, RSA-2048 | **515,100** | 505,965 (`compute_deviation_properties(...).inner_loop_count`) | **1.0181** | 1.0688→1.0002 over *n* at fixed `pieceCount`; 0.9998→1.1431 over `pieceCount` at fixed *n* | **2 wrong variant** | **AGREES on the exponent**; we iterate over `n + pad·pc`, the paper over `n + pad + 2` (it merges runways, `estimate_costs.py:170`) |
| 3 | GE2021 per-lookup-addition Toffoli | **5,323** | 5,333 (script); prose gives `2n + n·gpad/gsep + 2^(g0+g1)` (main.tex:712) | **0.9981** | FLAT→1 | 2 | **AGREES** |
| 4 | GE2021 QROM lookup Toffoli, `d = 10` | **1,023** | `2^(g0+g1) − 1 = 1023` (script `lookup_depth`) | **1.0000** | exact | — | **AGREES exactly** |
| 5 | GE2021 `cosetPrepFromZero`, share of the RSA-2048 total | **0.6336 %** | main.tex:1008 calls it negligible | — | →0 as *n* grows (1.56 % at 512, 0.0063 % at 262144) | — | **THEIRS IS RIGHT** — see Retraction R3 |
| 6 | **Gidney 2025** per-shot Toffoli, RSA-2048 | **778,279,263** | **772,976,317** — the paper's own model with every 50 % branch **taken** | **1.00686** | **FLAT**: 1.00663 → 1.00321 over the seven `tbl:logical-costs` widths | — | **AGREES** |
| 7 | Gidney 2025 per-shot Toffoli vs the paper's **expectation** | 778,279,263 | 712,920,044 (`CostConfig.from_params(n=2048,l=21,s=8,w1=6,w3=3,w4=5,len_acc=33)`) | 1.0917 | drifts 1.108 → 1.043 | — | **DIFFERENT QUANTITY, not a gap** — ours is a worst-case bound, theirs an expectation over 50 % measurement branches |
| 8 | Gidney 2025 `loop1` per call, RSA-2048 params | **18,832** | **18,832** | **1.0000** | exact | — | **AGREES exactly** |
| 9 | Gidney 2025 whole-program Toffoli column | 7,093,016,710 (ours × E(shots)=9.1137) | 6,497,351,306 = published **6.5e+09** | 1.0917 | — | — | **DIFFERENT QUANTITY** (row 7's bound-vs-expectation, carried to the table) |
| 10 | **CainXu** `qclaInPlace` toffoli | `10n − 6w(n−1) − 6⌊lg(n−1)⌋ − 12` | Draper log-adder.tex:654-655, **same closed form** | **1.0000** | exact at 15 widths | — | **AGREES exactly** |
| 11 | CainXu `qclaInPlace` clifford | `(4n−5) + (2n−2)` | Draper: "4n − 5 controlled-NOTs, and 2n − 2 negations" | **1.0000** | exact at 15 widths | — | **AGREES exactly** |
| 12 | CainXu `qclaOutOfPlace` toffoli / clifford | `5n − 3w(n) − 3⌊lg n⌋ − 1` / `3n − 1` | Draper log-adder.tex:521-523, same | **1.0000** | exact at 15 widths | — | **AGREES exactly** |
| 13 | CainXu `qclaCarry` toffoli | `4n − 3w(n) − 3⌊lg n⌋ − 1` | Draper eq. (`oneway-size`), log-adder.tex:423-426 | **1.0000** | exact at 15 widths | — | **AGREES exactly** |
| 14 | CainXu `qclaCtrlInPlace` toffoli | `2n + ipToff(n)` | **no Draper number exists** — `extensions-sec` builds no controlled adder | — | — | — | **OURS ONLY**, and the `.prog` says so at line 130 |
| 15 | CainXu unary-lookup toffoli / meas, `q_a = 10` | **1,023 / 1,023** | main.tex:676 "`2^{q_a}` Toffolis and `2^{q_a}` mid-circuit measurements" = 1024 | 0.9990 | exact `2^d − 1` at every *d* | 1 leading term | **AGREES** (paper states the leading term; `2^d − 1` is the exact unary count) |
| 16 | CainXu adder toffoli / meas, 1062-bit | **2,124 / 0** (Cuccaro MAJ-UMA) | main.tex:635 "`q_A` Toffoli gates, and `q_A` mid-circuit measurements" = 1062 / 1062 | 2.00 / 0 | flat ×2 | **3 different cost model** | **DIFFERENT VARIANT** — CainXu assumes the Gidney-2018 measurement-based halved adder; our `relocAdder` is the Cuccaro 2n adder that GE2021's own model uses (1905.09749 main.tex:520, 593) |
| 17 | GE2021 top-line `meas` | 1,647,812,180 | measurement **depth** ≈ 1,592,777,820 from main.tex:713 | *(1.035)* | — | — | **DIFFERENT QUANTITY — DO NOT QUOTE THIS RATIO.** Theirs is a *depth* of a measurement-based adder; ours is a *count* whose adder contributes **zero** measurements. The two agree to 3.5 % **by coincidence** (our `W = 2124` unlookup word width happens to equal their `2·gsep + 2·gpad`) |
| 18 | GE2021 top-line `qubits` | 54,358 | `3n + 0.002 n lg n` = 6,189 (tbl:comparison) | 8.78 | — | 2 | **OURS IS HIGHER, AND UNPROVED** — `specCostOK` does not constrain `qubits`. 35,700 of the 54,358 is `numWinMul × zoneStride` = 425 lookup address zones allocated at once where the paper reuses one |

---

## 1. GIDNEY–EKERÅ 2021 (`Library/1905.09749`)

**Arbiter:** `source/anc/estimate_costs.py`, which the paper says generates its figures and which
reproduces the published `tbl:comparison` row (0.4 / 2.7 / 9.9 billions at *n* = 1024 / 2048 / 3072)
to two significant figures — I checked: 0.4067 / 2.6983 / 9.8849.

`python scripts/surveys/ledger_run_arbiters.py --ge2021`

| n | OURS toffoli | SCRIPT toffoli | ratio | iters ours | iters scr | r_it | per-it ours | per-it scr | coset % |
|---|---|---|---|---|---|---|---|---|---|
| 1024 | 409,395,176 | 406,664,311 | 1.00672 | 126,776 | 126,846 | 0.99945 | 3,195 | 3,206.0 | 1.0687 % |
| 1536 | 1,380,558,480 | 1,341,750,095 | 1.02892 | 364,212 | 355,882 | 1.02341 | 3,764 | 3,770.2 | 0.7203 % |
| **2048** | **2,758,974,004** | **2,698,295,530** | **1.02249** | **515,100** | **505,965** | **1.01805** | **5,323** | **5,333.0** | **0.6336 %** |
| 3072 | 10,182,072,320 | 9,884,932,441 | 1.03006 | 1,460,800 | 1,422,454 | 1.02696 | 6,944 | 6,949.2 | 0.3872 % |
| 4096 | 23,866,536,432 | 23,037,992,057 | 1.03596 | 2,612,940 | 2,528,255 | 1.03350 | 9,108 | 9,112.2 | 0.2946 % |
| 6144 | 78,723,600,624 | 75,894,506,751 | 1.03728 | 5,879,340 | 5,678,087 | 1.03544 | 13,364 | 13,366.2 | 0.2004 % |
| 8192 | 184,779,999,424 | 177,904,057,713 | 1.03865 | 10,462,128 | 10,087,431 | 1.03714 | 17,636 | 17,636.2 | 0.1517 % |

Each row's `OURS` is the Lean-evaluated `resource` line at the script's *own* optimal
`(g0, g1, gsep, gpad)`; e.g. RSA-2048 is
`bits=2048 cm=38 wExp=5 wMul=5 gSep=1024 pieceLen=1062 numMults=606 numWinMul=425`.
`numMults = ⌈n_e/g0⌉ = 606` because our `requires` demands `numMults·wExp = n_e` exactly and the
script's `n_e = 3029` is not divisible by 5.

### ⚠ This column looks like it drifts. It does not — it drifts in the WRONG parameter.

The ratio above rises 1.0067 → 1.0387, but *n* and `pieceCount` grow together in that sweep
(the script's optimal `runway_sep` saturates at 1024, so `pc` goes 1 → 8). Separated:

```
A) pieceCount pinned at 2 (gSep = n/2)      B) n pinned at 8192, pieceCount swept
   n=    512  total=1.079717                   pc=  1  total=1.001038
   n=   1024  total=1.042501                   pc=  2  total=1.005946
   n=   2048  total=1.022488                   pc=  4  total=1.015154
   n=   4096  total=1.012582                   pc=  8  total=1.034180
   n=   8192  total=1.005946                   pc= 16  total=1.071021
   n=  16384  total=1.002962                   pc= 32  total=1.145935
   n=  65536  total=1.000812
   n= 262144  total=1.000187
```

**CONVERGES to 1 in *n*, DRIFTS in `pieceCount`. Our exponent in *n* is right.**

### Where the 2.2 % comes from, term by term

* **iteration count, ×1.0181.** Ours `2·numMults·numWinMul` iterates over `pieceCount·pieceLen =
  n + gpad·pc = 2124` bits; the script iterates over `mul_in_bits = n + gpad + 2 = 2088`
  (`estimate_costs.py:170`, comment: *"Temporarily adding carry runways into main register avoids
  need to iterate over their bits"*). The paper's prose agrees with its code —
  `LookupAdditionCount = (2 n n_e / g0 g1)·((gsep+1)/gsep) + O(n_e lg n)` (main.tex:698) is
  `n + n/gsep + O(lg n)`, i.e. the runways reduced to **one qubit each** before the multiply-add.
  **We pad every piece to full width.** Rung 2, and the excess is `gpad·(pc−1) − 2 = 36` bits — an
  additive Θ(gpad·pc), never an exponent.
* **per-iteration Toffoli, ×0.9981.** Lookup is `2^10 − 1 = 1023` on both sides, **exactly**.
  Addition: ours `pc·2·pieceLen = 4248`, script `pc·(2·pieceLen − 1) = 4246` — off by `pc`.
  Unlookup: ours `toffPhaseup(10) = 52` (two AND-ladder power-product halves), script
  `2·√(2^10 − 1) = 63.97` (measurement-based uncomputation, main.tex:595). Ours is **cheaper**;
  both sides call this term negligible.
* **coset preparation, +0.63 %.** The script counts none of it (its `tof_count` is the inner loop
  only). See Retraction R3.

### The `meas` trap

Our `meas` at RSA-2048 is 1,647,812,180; the paper's measurement-depth formula
`LookupAdditionCount × (2·gsep + 2·gpad + 2^(g0+g1))` gives 1,592,777,820, a 3.5 % "agreement".
**It is a coincidence and the row must not be quoted as agreement.** Their 2124 is the
measurement *depth* of a measurement-based adder; our 2124 is the unlookup word width `W`, and our
adder (`relocAdder`, Cuccaro MAJ/UMA) has `meas: 0`. Different construction, different quantity,
numerically adjacent by accident.

---

## 2. GIDNEY 2025 (`Library/2505.15917`)

**Arbiter:** the vendored full source at `Library/2505.15917/software/gidney2025-code`, whose
`CostConfig.from_params` reproduces `assets/gen/logical-cost-table.tex` exactly — I checked all
seven rows of both the `Toffolis` column (1.1e9 … 2.7e11) and the `Qubits` column
(742 / 1074 / 1399 / 2043 / 2692 / 3978 / 5261).

`python scripts/surveys/ledger_run_arbiters.py --gidney2025`

| n | P | ours/shot | paper WORST/shot | r | paper EXPECT/shot | r | ours × E(shots) | published | r |
|---|---|---|---|---|---|---|---|---|---|
| 1024 | 6,088 | 129,574,660 | 128,721,484 | **1.00663** | 116,986,864 | 1.10760 | 1,200,615,721 | 1,083,979,446 | 1.10760 |
| 1536 | 11,703 | 377,144,375 | 373,632,195 | **1.00940** | 340,015,328 | 1.10920 | 3,457,487,720 | 3,117,105,798 | 1.10920 |
| **2048** | 20,871 | **778,279,263** | **772,976,317** | **1.00686** | 712,920,044 | 1.09168 | 7,093,016,710 | 6,497,351,306 | 1.09168 |
| 3072 | 46,812 | 2,183,670,084 | 2,171,777,276 | **1.00548** | 2,036,841,686 | 1.07209 | 19,834,274,345 | 18,500,632,076 | 1.07209 |
| 4096 | 72,875 | 4,761,039,325 | 4,732,432,472 | **1.00604** | 4,437,798,846 | 1.07284 | 43,193,975,240 | 40,261,413,896 | 1.07284 |
| 6144 | 163,840 | 13,921,876,480 | 13,857,564,160 | **1.00464** | 13,193,930,240 | 1.05517 | 125,830,654,831 | 119,251,229,120 | 1.05517 |
| 8192 | 291,499 | 30,803,077,083 | 30,704,397,840 | **1.00321** | 29,522,952,392 | 1.04336 | 278,338,046,002 | 266,770,779,692 | 1.04336 |

**Against the paper's WORST case the ratio is FLAT at 1.0032 – 1.0094 across all seven widths.**
That is the honest comparison: a `resource` line in this tree is a worst-case bound, while the
paper's column averages the `if …mx_rz():` branches at 50 % (`_detailed_example_code.py:242-244`,
`:290-292`, `:316-318`; weights at `_execution_config.py:406-412` and the single
`phase_flip_if_cmp: inner_iters` covering two branch sites in `_estimate_cost_unloop3`). **Two
different quantities, both correct — say which when quoting.**

`OURS` is the parsed `resource` line's `toffoli`, evaluated at `P = 1` and `P = 2` and extrapolated:
the line is **exactly linear in `P`**, verified at `P = 1, 2, 10, 1000, 4000`
(`37,289·P + 52,494` at RSA-2048, residual 0 at every point). The two `toffQft(mx,gradBits)` +
`toffQft(my,gradBits)` terms (31,950 at `gradBits=26`) are subtracted, because the paper's cost
model counts no phase-gradient/QFT Toffolis at all (`_cost_config.py` hits `alloc_gradient` and
`continue`s).

### Per-subroutine, per prime, at RSA-2048 params

`m=1280 W1=214 w1=6 D=32 cl=21 w3=3 W3a=7 W3b=7 ell=21 w4=5 W4=5 f=33`

| subroutine | OURS | paper EXPECT | paper WORST | ours / worst |
|---|---|---|---|---|
| `gLoop1` | **18,832** | 18,832.00 | 18,832.00 | **1.00000** |
| `gLoop2` | 561 | 704.00 | 704.00 | 0.79688 |
| `gLoop3` | 3,522 | 3,556.00 | 3,556.00 | 0.99044 |
| `gLoop4` | 785 | 613.75 | 761.25 | 1.03120 |
| `gUnloop3` | 13,028 | 9,747.75 | 12,477.75 | 1.04410 |
| `gUnloop2` | 561 | 704.00 | 704.00 | 0.79688 |
| **per prime** | **37,289** | 34,157.50 | 37,035.00 | **1.00686** |

The 37,289 is an independent check on the top line: it is exactly the slope measured from the
whole-program `resource` expression, and `P·34,157.5 + 18,832 = 712,920,044.5` reproduces the
arbiter's own per-shot figure.

Three primitive-level differences, all identified, none an error:

* **`loop2` / `unloop2`, ours 0.797×.** Ours prices each of the 11 add pairs at its true width
  (`Σ_{u<D−cl}(2(D−1−u)−1) = 561`); the paper's `simplified_costs` bills *every* adder in a
  subroutine at `max(seen_adder_sizes)` (`_execution_config.py:930`), giving `22 × 32 = 704`.
  **Ours is tighter, and the paper's own code says it is a simplification.** Rung 3.
* **an *n*-bit adder is `n−1` Toffolis for us, `n` for them; a `2^a` QROM is `2^a − a − 1` for us,
  `2^a − a − 2` for them** (their `N − N.bit_length() − 1` with `N = 2^a`). In `loop1` the two
  cancel exactly — 31 + 57 = 32 + 56 = 88 — which is why row 8 is exact.
* **phase lookups.** Their toffoli map writes `max(0, 2**(N1//2 - N1 - 1))`, which at `N1 = 3`
  evaluates to **0.125**, not 4 — an exponent slip in `_cost_config.py:65-71` that makes every
  phaseup essentially free in their count. Ours charges `toffVent(2w3) = toffLk(3)+toffLk(3) = 8`.
  Repairing their formula to the `2^a − a − 1` convention their QROM line already uses moves
  RSA-2048's expectation from 712,920,044 to 735,585,921 (+3.2 %). ⚠ **This is a defect in the
  paper's cost *script*, not in the paper's construction, and it is small; ours is the conservative
  side.** Flagged, not scored as a gap, because the arbiter is the code as published.

### `gGradientPrep` vs "159 T gates"

The only T count Gidney 2025 publishes is main.tex:1660 — *"The first 11 qubits of the state are
prepared using a total of 159 T gates"*, the rest approximated by |+⟩ (`tbl:gradient-decompositions`,
gridsynth). Ours at `gradBits = 26` is `t = 1`, `rot = 23`, `clifford = 28`: we keep the small-angle
`Rz`s **unsynthesised**, as a `rot` count, and we charge one for *every* qubit above the third
rather than stopping at the eleventh. **DIFFERENT QUANTITY (rung 3, no synthesis in our model), and
in any case the paper says it "simply ignores" this term in its cost estimates.** Not a gap.

---

## 3. CAINXU 2026 (`Library/2603.28627`)

**CainXu publishes no Toffoli count for any full algorithm.** It *takes* Gidney 2019/2025's counts
as input (main.tex:721, 727) and contributes an architecture, a time-per-Toffoli, and a
ripple-vs-carry-lookahead **depth** comparison. So the only thing our proved `resource` lines can be
checked against is the adder it cites: **Draper, quant-ph/0406142**.

`python scripts/surveys/ledger_run_arbiters.py --draper`

| our unit | our `resource` line | Draper | widths checked | disagreements |
|---|---|---|---|---|
| `qclaCarry` toffoli | `4n − 3w(n) − 3⌊lg n⌋ − 1` | log-adder.tex:423-426 eq. (`oneway-size`) | 15 | **0** |
| `qclaOutOfPlace` toffoli | `5n − 3w(n) − 3⌊lg n⌋ − 1` | log-adder.tex:521-523 | 15 | **0** |
| `qclaOutOfPlace` clifford | `3n − 1` | same line, "3n − 1 controlled-NOTs" | 15 | **0** |
| `qclaInPlace` toffoli | `10n − 6w(n−1) − 6⌊lg(n−1)⌋ − 12` | log-adder.tex:654-655 (`mod-2n-sec`) | 15 | **0** |
| `qclaInPlace` clifford | `(4n−5) + (2n−2)` | same line, "4n − 5 controlled-NOTs, and 2n − 2 negations" | 15 | **0** |
| `qclaCtrlInPlace` | `2n + ipToff(n)` | **none — Draper builds no controlled adder** | — | ours only |

Widths: 5, 8, 15, 16, 17, 31, 32, 33, 63, 64, 100, 127, 128, 1024, 1062 — chosen to straddle
`w(n)` and `⌊lg n⌋` discontinuities, which is where a wrong variant would show. **75 of 75 cells
agree exactly.**

This is the strongest agreement in the ledger, and it is the only place where **`clifford` is
comparable to a published number and matches.**

### What replacing the ripple adder with QCLA costs in Toffolis

Both columns below are *our own* proved lines, evaluated at identical points:

| n | `cainxu2026` (QCLA) | `ge2021Ideal` (ripple) | ratio |
|---|---|---|---|
| 1024 | 1,472,285,160 | 409,395,176 | 3.596 |
| 2048 | 11,412,654,004 | 2,758,974,004 | **4.137** |
| 4096 | 112,267,522,512 | 23,866,536,432 | 4.704 |
| 8192 | 891,350,276,032 | 184,779,999,424 | 4.824 |

At the adder itself: `ipToff(1062) = 10,524` against `toffRelocAdder(1062) = 2,124`, a factor
**4.955**. This is the expected QCLA trade — Θ(log n) depth for ≈5× the Toffoli count — and it is
consistent with Draper. ⚠ It is worth recording against CainXu's own time model: the speedup in
`app:time_efficient` is computed by *"[taking] the ratio of these time estimates with the depth of
the carry-lookahead adder"* (main.tex, app:time_efficient_resource), i.e. the ripple side is priced
by Toffoli **count** × time-per-Toffoli while the QCLA side is priced by **depth**, with the ≈5×
count increase entering only through the `P`-per-batch magic-state throughput. That is a statement
about the paper's time model, not about any resource key we prove, so it is listed here as context,
not as a ledger row. (See also the standing finding that `P = 1160` is unreachable under
physical-support disjointness.)

---

## RETRACTIONS AND CORRECTIONS

**R1 — "RSA-2048 target ~713,477,378 Toffoli per shot" (Gidney 2025).** ✗ **Not reproduced.** The
arbiter gives **712,920,044** at the published row (`n=2048, s=8, l=21, w1=6, w3=3, w4=5, f=33`),
confirmed twice: once through `CostConfig.from_params(...).toffolis × keep_rate / num_shots` and
once by summing the per-subroutine breakdown, which also reproduces `6,497,351,306` = the published
`6.5e+09`. The circulated figure is 0.078 % high.

**R2 — "our per-shot ratio was measured 1.0070 → 1.0026 across the seven cost-table widths."**
Direction and flatness confirmed; **the endpoints are 1.00663 → 1.00321**, and the sequence is not
monotone (it peaks at 1.00940 at *n* = 1536). "FLAT at 1.003 – 1.009" is the defensible statement.

**R3 — `cosetPrepFromZero`.** The earlier claim that *the paper* was wrong is **confirmed
retracted**: the coset prep is **0.6336 %** of the RSA-2048 total on our fixed construction, and its
share falls monotonically with *n* (1.5589 % at 512 → 0.0063 % at 262,144), so main.tex:1008's
"negligible" is right. Two sub-corrections to the retraction itself:
* the "53×" was indeed a ratio of loop lengths quoted as a ratio of gadget costs; the true factor is
  `(2·bits + 1)/(cm + bits + 1) = 4097/2087 = ` **1.963** at RSA-2048 — re-derived, and it is the
  exact ratio between the stale `toffMulInPlace` form and the shipped `toffMulFromLow` form.
* the "a Θ(cm·n) prep is 0.012 %" figure does **not** describe our fixed construction. Our fixed
  `toffCosetPrep(bits,cm) = cm·2·bits + bits·2·bits + 2·bits` is still Θ(n²), because only the
  **first** multiply-accumulate narrows (the `.prog` explains why at line 120-124). 0.6336 % is the
  number for what we ship.

**R4 — "CainXu `qclaInPlace` vs Draper … gap grows as 6k−2 at n = 2^k, so no constant fudge closes
it. Is this still live?"** ✗ **NOT LIVE.** `CainXu2026.prog:125` now reads
`ipToff(n, lg) = 10*n - 6*wgt(n - 1) - 6*ilog2(n - 1) - 12`, which is Draper's `mod-2n-sec` form
character for character, and the circuit was rebuilt to match (the `.prog` records this at lines
119-124: the body used to run the full *n*-bit carry tree twice where `mod-2n-sec` runs the
(*n*−1)-bit one). **0 disagreements over 15 widths.** The old `10n − 6w(n) − 6⌊lg n⌋ − 2` is gone.

**R5 — "specCostOK constrains 5 of 9 keys."** Confirmed at `QParamMeaning.lean:909-918`:
`toffoli t clifford rot meas` are checked; `depth toffdepth width ops qubits` fall through the `_ =>
True` arm. Row 18's `qubits` gap is therefore not a broken theorem — there is no theorem.

**R6 — the 77 welded columns.** Confirmed by count, not by memory:
`grep -rho "theorem [A-Za-z0-9_]*_R_count_parsed_holds" FormalRV/Audit/<paper>/ | sort -u | wc -l`
gives CainXu2026 **33**, Gidney2025 **25**, GidneyEkera2021 **19** = **77**. `qclaInPlace`,
`ge2021Ideal`, `gidney2025` and `cainxu2026` are all among them, so every headline row above sits on
a proved column.

---

## ⚠ LIVE DEFECT FOUND WHILE CHECKING "ARE THE FIXES REFLECTED?"

The four fixes named in the campaign brief are all present **in the `.prog` rail**. Verified:

* the CZ-costs-three-Cliffords fix — `Gidney2025.prog:120` `cliffVent … + 3*czVent`, `:152`
  `cliffL4Step … + 3*czVent`, `:162` `cliffU3Step … + 3*czVent`, `GE2021.prog:91`
  `cliffUnlookup … + 3*czUnlookup`, `:832` `clifford: 3*czMasked`, `CainXu2026.prog:231`
  `cliffUnlookup … + 3*czUnlookup`. ✅
* `gGradientPrep`'s `t` and `rot` are now disjoint: `t: (if 3 ≤ g then 1 else 0)`,
  `rot: max(0, g − 3)`. ✅
* the IQFT split is disjoint: `tIdealRead = 2·Σ min(L,1)`, `rotIdealRead = 2·Σ max(L−1,0)`, and
  `min(L,1) + max(L−1,0) = L`. ✅
* `primer.prog` `rungCell` is priced as a **singly**-controlled `Rz`: `t = 2` / `rot = 2` /
  `clifford = 2`, which is `crzCost (k+1) = rzCost(k+2) + rzCost(k+2) + {cliff := 2}`
  (`FormalRV/QParam/GateLang.lean:1787-1788`). ✅

**But none of the four reached the `.qppm` rail.** Measured by comparing every `define` the two
files share:

| pair | shared defines | differing | what differs |
|---|---|---|---|
| `Gidney2025.prog` ↔ `.qppm` | 117 | **11** | `cliffAdd 14n−15` vs `12n−13`; `cliffCmp 13n−3` vs `11n−3`; `cliffPPTotal 5(2^k−k−1)+2k+2` vs `3(…)`; `cliffAddConst`, `cliffAddConstNC`, `cliffCondAdd`, `cliffBack` all 14→12 / 15→13; `cliffVent` missing the `3×` on `czVent`; `cliffL4Step` and `cliffU3` / `cliffU3Step` missing the second `3*czVent` term (and `cliffU3Step` still carries the deleted `vOff` parameter) |
| `GE2021.prog` ↔ `.qppm` | 56 | **2** | `toffCosetPrep` / `cliffCosetPrep` still use the FULL-width `toffMulInPlace` / `cliffMulInPlace` — the pre-`50b5e466` form, i.e. **1.963× too expensive** |
| `CainXu2026.prog` ↔ `.qppm` | 68 | **4** | the same two coset lines, **plus** `tIdealRead 3·Σ min(L,1)` and `rotIdealRead 3·Σ L` — the un-fixed double-billing (`min(L,1) + L`, not `min(L,1) + max(L−1,0)`) and a stale `3×` where the `.prog` has `2×` |

Every one of these makes the `.qppm` *disagree with the `.prog` it is supposed to be the compilation
of*, and in the Gidney 2025 case the direction is **under-pricing Cliffords by exactly the CZ factor
the `.prog` fix was about**. I have not touched these files (read-only mandate); they need the same
edits the `.prog`s already received.

---

## STANDING CAVEATS

* **`crzCost` is a recorded open item** (`crzcost-prices-two-rotations-where-the-lowering-emits-three`):
  its own docstring at `GateLang.lean:1792-1795` describes a five-leaf lowering with **three** `Rz`
  while `crzCost k = rzCost(k+1) + rzCost(k+1) + {cliff := 2}` prices **two**. **I did not
  re-measure this in this session** — it is listed because if it holds it shifts the `rot` and `t`
  keys tree-wide. It cannot touch any row above: `toffoli` does not read it, and no paper in this
  set publishes a rotation count.
* Our `requires` at Gidney 2025's published RSA-2048 parameters is **not satisfiable as written**:
  `P·W4·(Mtrunc(765770679491,20) − 1) < trunc ≤ 2^f` needs `trunc > 20871·5·730295 ≈ 7.6e10` while
  `2^f = 2^33 ≈ 8.6e9`. `trunc` appears in no `toffoli` term, so the row-6 number is unaffected, but
  the *whole-program spec* does not admit the paper's own optimum. Worth its own investigation.
* Fuel stability was checked on every number reported here (fuel 64 vs 96, `[STABLE]` in all runs).
  An under-fuelled `elabAt`/`evalF` prices a plausible wrong number, so this is not decoration.

---

## ONE-PARAGRAPH ANSWER

**Yes, on the key that can actually be compared, and the residuals are understood.** Toffoli counts:
Gidney 2025 agrees to **0.3 – 0.9 %** against its own model's worst case, flat across all seven
published widths (the 4 – 11 % against its *published* column is bound-vs-expectation, not a gap);
Gidney–Ekerå 2021 agrees to **2.2 %** at RSA-2048, a gap that converges to zero in *n* and is
entirely the runway-padding variant; CainXu 2026's QCLA family agrees with Draper **exactly**, in
both `toffoli` and `clifford`, at all fifteen widths tested. No paper in this set publishes a
Clifford, T, or rotation column except Draper, so those columns are internal consistency everywhere
else, and the ledger says so on every row.
