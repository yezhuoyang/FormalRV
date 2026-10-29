# Gidney2025: repair of finding S2 (design)

[Soundness audit](../maintenance/SOUNDNESS_AUDIT_2026-10-10.md)

Owner decisions of 2026-10-10: repair approved; (a) maskBits 28, and the paper's ε/S step is documented as a gap (audit report, S2b); (b) L ≥ N^214 and Δ_N(L) < 2^-33; (c) witness h = g^-d; (d) exact QFT in the assumption, AQFT gap proved; (e) the ideal masked state in program units (N≫t). Agreed with formalrv-e1 (Gidney2025 lane). Work proceeds on branch `g25-s2-repair` and lands when `FormalRV.Targets.All` is green.

**Status 2026-10-11.** Stages 1–5 of §6 are landed (`47f17067`): the instance, the program text, the regenerated `.qppm`/`.qec` (formalrv-e1), the witness, and groups G0–G2 plus the paper-point modules (§4a took about a day, not the 6–10 estimated; `Targets.All` 12,055 jobs green). Open: stage 6, the new assumption (§4b) and theorems T1–T9 (§4c), as ordinary PRs on the shared branch; the points are re-recorded once by formalrv-e1.


2026-10-10. Read-only analysis of `D:/formalrv_work/soundness-20261010/tree`. Paper: `Library/Gidney2025/source/main.tex` (written ml.), with its reference code `assets/gen/{simple,detailed}_example_code.py` (sec./det.). Stage files are in `FormalRV/Audit/Gidney2025/Gidney2025.prog/`. The numerical checks named below (`check_item2`, `check_sign`, `check_delta`, `count_primes`, `bound_table`) were design-time scripts on toy instances; they were removed on 2026-10-11 (history: `85b9d021`, `docs/maintenance/soundness-2026-10-10/s2design/`). Their results are quoted where they were used; at the paper point the statements are the theorems of §4c or are listed there as open.

**V** means verified, by reading the code or by running a check. **I** means inferred.

## 0. Findings

| # | Finding | Status |
|---|---|---|
| F1 | The loop4 circuit is already the paper's modular adder: `gLoop4Step.spec` ensures `(acc + C) % trunc`. Only the `requires` of `gOnePrime`, `gPrimes`, `gApproxModexp` and `main` force `trunc` so large that it never wraps, and they state the word unreduced. | V |
| F2 | Item 2 holds: the residues are those of the unreduced per-bit product ∏M_k^{e_k}. Toy: 1852/4096 exponents correct; window-dlog tables give 4096/4096. RSA point (3 random e): len X(e) ≈ 1.29M bits against len L = 436,918, and Δ_N(X mod L mod N, truth) = 0.18–0.24. | V (`check_item2.out`) |
| F3 | The point's instance breaks the paper's conditions: Δ_N(L) = 0.497 (needs < 2^-33); log_N L = 213.34 < W1 = 214; shT = 2032 gives N≫t = 36,269 (16 bits). The paper's t = 2015 gives 4,753,864,465. | V |
| F4 | Sign. `ehGoodPair(d·j + 2^m·k)` (header :104) fits the label g^{a−db}, as does `modular_fourier_sum_eq_ehProb`. The witness has h = g^{+d} (`RSA2048Residue/Multipliers.lean:31`). On a toy the predicate then catches 0.23 of the mass, not 0.46. | V on toy (`check_sign.out`); I at the point |
| F5 | `Assumption2Gap` also absorbs the approximate frequency readout (gradBits = 32). | V |
| F6 | The rigorous transfer loses √(2ε/S). At f = 33 the bound is ≈ 0.112 with maskBits = 26 and ≈ 0.130 with maskBits = 28. | V (arithmetic) |

## 1. The paper's construction

- **Residue system.** L = ∏P of ℓ-bit primes (ml.198-206). M_k = g^{2^k} mod N (ml.240-244). L ≥ N^m, where m is "the number of multiplications" (ml.254-257, 864).
  - r_j = (∏M_k^{e_k}) mod p_j and u_j = (L/p_j)·inv(L/p_j) (ml.262-269).
  - V = (Σ r_j u_j) mod L mod N (ml.271-288).
- **Truncation and accumulator.** t = len N − f. The circuit adds (s mod N)≫t, and the accumulator is "operated modulo N≫t" (ml.302-305, 313-326).
- **Multiple-of-L error.** It is not corrected. It is made negligible by choosing P with Δ_N(L) < 2^-f (ml.328-343).
  - Then Ṽ = (Σ (s_k mod L mod N)≫t) mod (N≫t), with deviation O(A·2^-f + A·Δ_N(L)) (eq deviated-sum-2, ml.367-380).
  - C_{j,k} = (((u_j≪k) mod L mod N)≫t) mod (N≫t) (ml.384-397). eq modevbound is at ml.401-404.
- **Assumption 1** (ml.346): "A set P of small primes satisfying (∏P) ≥ N^m and Δ_N(∏P) < 2^{-f} can be found in O(2^f · poly(m · len N)) expected time by randomly varying the primes included in P." The proof only needs the inequality, checked on the concrete P.
- **Windows.** D_{p,k} = dlog_{g_p}(M_k mod p) (ml.888-892). Prime condition (ml.899-906): "M also depends on windowing". V_p = g_p^{S_p mod (p−1)} (ml.917-926).
  - Loop1 tables hold "the discrete logarithm of the combined product" (ml.932-934). Larger w1 "reduces the effective number of multiplications, which by eq bound-L reduces the required size of the residue system" (ml.936-937).
  - So the window product is reduced mod N, and L ≥ N^{W1} with W1 = ⌈m/w1⌉ (ml.1035).
  - Merged differences D_{p_j} − D_{p_{j−1}} (ml.947-958); windowed loop4 (ml.943).
- **Modular adder.** Subtract p − T, then fix the borrow (ml.972-978). det.213-247 (loop4) runs `Q_acc −= table`, `Q_acc[:-1] += Q_acc[-1].ghz_lookup(trunc)`, then `mx_rz` and a compare-phase fix, with `trunc = conf.truncated_modulus`. sec.30 asserts `L >= N**m and L % N < N >> f`.
- **Mask.** s is uniform on [0,⌈SN⌉), the output register is initialised to s, f̃ is added, and the whole register is measured (ml.455-459). States are at ml.466-494; det.24-28 uses `len_accumulator+1` qubits and `scatter_range = 1<<mask_bits`.
- **Deviant shots.** Infidelity ≤ ε/S (ml.496-506), treated "as contributing a chance of the algorithm failing" (ml.508).
  - **Assumption 2** (ml.789-791): "When using a superposition mask that covers a proportion S of the output space, the cost of using masking can be roughly estimated by multiplying the expected number of shots by 1/(1−S)."
  - P_deviant ≤ S + ε/S (ml.797-803); S = √ε gives 2√ε (ml.805-815).
  - RSA-2048 row (`logical-cost-table.tex`): f = 33, m = 1280, w1 = 6, w4 = 5, ℓ = 21, P_dev = 1.25%.

## 2. The program today, compared with the paper

| Element | Program (file:line) | Matches? |
|---|---|---|
| Loop1 tables | header `Gidney2025.prog:37-47` (`lk1` sums per-bit dlog differences); laws `main.spec.prog:46-50`; `weightedWindows` in `FormalRV/Audit/Gidney2025/Semantic/Primes/HoareDlogTelescoping.lean` | **no** (unreduced product) |
| C table | header :88 `lookup4Val` | yes |
| Loop4 adder | `gLoop4Step.prog:4-19` (`gidneyModAddSub`, borrow CX, `conditionalAddPNC(trunc)`, X-measure, `when`: `lookupPP`+`gidneyCompare`); `gLoop4Step.spec.prog:34`, `gLoop4.spec.prog:34` ensure `% trunc` | yes |
| Accumulator modulus | no-wrap `requires`: `main.spec.prog:5`, `gApproxModexp.spec.prog:8`, `gPrimes.spec.prog:9`, `gOnePrime.spec.prog:9,36,59`; unreduced ensures `gOnePrime.spec.prog:69`, `gPrimes.spec.prog:63`, `gApproxModexp.spec.prog:63`; `FormalRV/Audit/Gidney2025/Semantic/Composition/TopStart.lean` `eA` | **no** |
| Point parameters | `pv_shT`, `pv_trunc`, `pv_maskBits` in `FormalRV/Audit/Gidney2025/Semantic/Validation/PaperPointTables.lean`: shT = 2032, trunc = 2^33, maskBits = 26 | **no** (paper: t = 2015, trunc = N≫t) |
| L | `prod_bound` in `FormalRV/Shor/Witness/RSA2048Residue/Primes.lean`: N^1280 ≤ L^6 | **no** (needs N^214 and Δ_N(L) < 2^-33) |
| Prime condition | `Multipliers.lean:57`, per-bit only | **no** |

`check_item2` transcribed the header defines literally (`lk1` … `approxResidue`) and added the repaired `lookup1`. Toy instance: N = 1050589, m = 12, w1 = 3, |P| = 9, log_N L = 4.30, f = 14.

| Variant | max Δ_N | mean Δ_N |
|---|---|---|
| Today (accumulator unreduced) | 0.4999 | 0.116 |
| Today's tables, accumulator mod T | 0.5 | 0.117 |
| Window tables, accumulator mod T (the repair) | 0.0092 | 0.0057 |

`check_delta`: the repaired word stayed within the bound δ of §4c on 3 seeds (for example 76 ≤ 197 in T-units).

## 3. Minimal faithful program change

No gadget body (`.prog`) changes, and no new adder is needed: `gLoop4Step` already reuses `gidneyModAddSub`, `conditionalAddPNC` and `gidneyCompare`.

| File | Change |
|---|---|
| `Gidney2025.prog` | `arrays` :7 becomes `Tanf, Tbar, Pmod, Pm1, Gpr, DLW`. :37-47 are replaced by the definitions below. `lookup1` keeps its name and signature, so `gLoop1.spec`, `tailAfterPrimes.spec` and every `lookupVal(…) = lookup1(…)` conjunct are unchanged. |
| `gApproxModexp.spec.prog`, `gPrimes.spec.prog` | :8/:9 become `2^maskBits ≤ trunc ∧ trunc ≤ 2^f`. :31 becomes `1 ≤ Mtrunc(modN, shT) ∧ Mtrunc(modN, shT) ≤ trunc`. :63 becomes `\|(s + approxResidue(P, y)) % trunc⟩`. |
| `gOnePrime.spec.prog` | :9 becomes `Mtrunc(modN, shT) ≤ trunc ∧ trunc ≤ 2^f`. The binders at :36/:59 become `Σ a < trunc`. :69 becomes `\|(a + accContrib(i, resAt(i, y))) % trunc⟩`. |
| `main.spec.prog` | :5 as for `gApproxModexp`. :46-50 and :53 as below. |

```
define winBitG(wW, mxW, j, b)   = if j*wW + b < mxW then 2^(j*wW + b) else 0
define winBitH(wW, mxW, j, b)   = (if j*wW + b < mxW then 0 else 2^(j*wW + b - mxW)) * (if j*wW + b < m then 1 else 0)
define winProd(wW, mxW, j, a)   = (powMod(baseG, Σ b < wW . bit(a, b)*winBitG(wW, mxW, j, b), modN)
                                   * powMod(baseH, Σ b < wW . bit(a, b)*winBitH(wW, mxW, j, b), modN)) % modN
define dwAt(wW, i, j, a)        = DLW[(i*W1 + j)*2^wW + a]
define dwAtP(nP, wW, i, j, a)   = if nP ≤ i then 0 else dwAt(wW, i, j, a)
define dwPrev(nP, wW, i, j, a)  = if i = 0 then 0 else dwAtP(nP, wW, i - 1, j, a)
define lookup1(nP, mxW, DW, wW, i, j, addr) = (dwAtP(nP, wW, i, j, addr) + 2^DW - dwPrev(nP, wW, i, j, addr) % 2^DW) % 2^DW

main.spec.prog :46-50 (two conjuncts for two):
  ∧ (∀ i < P . ∀ j < W1 . ∀ a < 2^w1 . dwAt(w1, i, j, a) < pAt(i) - 1)
  ∧ (∀ i < P . ∀ j < W1 . ∀ a < 2^w1 . powMod(gpAt(i), dwAt(w1, i, j, a), pAt(i)) = winProd(w1, mx, j, a) % pAt(i))
main.spec.prog :53 (appended last, so earlier conjunct indices are kept):
  ∧ 1 ≤ Mtrunc(modN, shT) ∧ trunc = Mtrunc(modN, shT)
  ∧ modN^W1 ≤ resProd(P) ∧ 2^f * bmodAbs(resProd(P), modN) < modN
  ∧ powMod(baseG, ehLogD, modN) * baseH % modN = 1
```

Notes on these changes:

- The dlog law implies the windowed prime condition.
- The last conjunct is F4 option (c), h = g^{−d}.
- Gadget specs keep `trunc ≥ Mtrunc`. Only `main` pins the paper's `trunc = N≫t`.
- The `dlogAfter` bounds keep their text and get easier: 214(p−1) < (p−1)·2^11.

**Coordination with the lookup-gadget session.** No changed file is, defines or edits `lookupPP`, `powerProduct`, `powerProductRelease`, a `phaseup*` gadget (none exists by that name today), `ventCorrectAt`, `gLoop1`, `gLoop4` or `gLoop4Step`. The links are indirect:

- The unchanged bodies of `gOnePrime` and `tailAfterPrimes` call `gLoop1` and `gLoop4`. Those call `powerProduct`, `powerProductRelease` and `lookupPP` (`gLoop1.prog`, `gLoop4Step.prog:5,16,20-33`).
- The repair changes the data they read: the `Tanf`/`Tbar` contents of loop1 (window dlogs) and of loop4 (new shT).

Coordination points:

- (i) The new lookup and phaseup gadgets must stay generic in `Tanf`/`Tbar`, as today's specs are.
- (ii) The `gLoop1`/`gLoop4` spec text must stay stable, or both sessions must rebase on one text.
- (iii) Both changes regenerate the same `.qppm`/`.qec`/`.sysprog`; formalrv-e1 sequences them.

## 4. Lean side

**(a) Modules affected.** 139 modules read this program. After the text change, run `scripts/checks/invalidate_stale_program_reads.py --delete` (S8).

| Group | Modules (in `Audit/Gidney2025/` unless rooted) | Area | Work |
|---|---|---|---|
| G0 | `Resource/Logical/Gadgets/{Bindings,Approx,OnePrime,Tail,Program}`, `Semantic/Bindings/HoareAdmissionDefinitions`, rfl shape lemmas | — | re-elaborate; fix conjunct indices |
| G1 window tables | `Loops/Loop1/{Composition/HoareLoop1Lookup,Composition/HoareLoop1LookupAgreement,State/HoareLoop1Value}`, `Primes/HoareDlog{Tables,Values,Telescoping,After,Bounds,Admission}`, `Primes/HoarePrimeResidueValue`, `Composition/Tail/HoareTailRow`, `Resource/Logical/Witnesses/{WitnessTablesAt,ResourceWitnessAdmissible,WitnessPoint}`, `Validation/PaperPoint{Tables,Requires,EndToEnd}`, `FormalRV/Shor/Witness/RSA2048Residue/{Primes,Chunk*,Logs,Multipliers}` | ≈6.4k lines | telescoping per window, not per bit; new primes; window logs |
| G2 accumulator | the 21 modules using the no-wrap reserve (`Primes/HoarePrime{AccumulatorBounds,StepAdmission,RecordWidth,CoherentInput,PrefixHandoff}`, `HoareContributionBounds`, `Contracts/HoareMaskAdmission`, `Primes/Coherent/*/{OnePrime*,Primes*}`, listed by grep), `Composition/ApproxModexp/Approx*`, `TopStart` (`eA := (x.2 + pre) % trunc`) | ≈7.8k lines | mostly deleting reserve arithmetic. Loop4 modules are unchanged. |
| G3 | `Composition/Top/{TopRow,TopRow3,TopRow4,TopNonvacuous}`, `Compilation/{TopSemantic,ArtifactMeetsSpec,ArtifactMeetsSpecCT,EndToEnd,PrintedSpec}`, `Validation/PaperPointEndToEnd`; retire the duplicate `FullSemanticCorrectness.Assumption2_MaskedPeriodFinding` | ≈2k lines | hypothesis swap |

**(b) The new assumption.** It is stated on the instance's ideal masked state, in program units (T = N≫t, W = 2^maskBits):

```lean
def fExact (u) (y : ℕ) : ℕ := u "baseG" ^ (y % 2 ^ u "mx") * u "baseH" ^ (y / 2 ^ u "mx") % u "modN"
def tModN (u) : ℕ := u "modN" / 2 ^ u "shT"
def eI (u) (x : ℕ × ℕ) : ℕ := (x.2 + fExact u x.1 / 2 ^ u "shT") % tModN u          -- ψ₁, ml.486-494
/-- good-pair mass of Σ_{y,s<W} |y⟩|eI(y,s)⟩/√(2^m W), output measured, exponents read by the
    EXACT two-register QFT (explicit Fourier sum, as in `ModularFourier`) -/
noncomputable def maskedIdealMass (u) : ℝ := ∑ e < tModN u, ∑ j k, [EHGoodPair … j k ∧ j ≠ 0] *
  ‖∑ y < 2^m, ∑ s < W, [eI u (y,s) = e] * ω(y,j,k)‖² / (2^(2m) * W)
/-- Assumption 2 (ml.785-792): a mask covering S = W/(N≫t) of the output space costs ≤ a factor 1−S. -/
def Assumption2 (u) : Prop := (1 - (2:ℝ) ^ u "maskBits" / tModN u) * idealMass u ≤ maskedIdealMass u
```

`idealMass` (`FormalRV/Audit/Gidney2025/Semantic/Composition/TopRow3.lean`, Σ ehProb) is kept. No program object appears in the assumption.

**(c) Theorems.** δ := A·(1 + (T+1)/2^f) + 1, with A = |P|·W4.

| Theorem | Statement | Home | Lines |
|---|---|---|---|
| T1 | resAt(i,y) = X(y) mod p_i, X = ∏_j winProd(j,y_j) < N^{W1} ≤ L | `Primes/` | ~300 |
| T2 | Σ r_i u_i ≡ X (mod L) | general, beside `Shor/Program/Gidney2025Residue.lean` (has contribOf/powMod) | ~150 |
| T3 | eq deviated-sum-2 with an explicit constant: cdist_T(Σ C mod T, ⌊(X mod N)/2^t⌋ mod T) ≤ δ | same | ~400 |
| T4 | ∀ y, cdist_T(eA, eI) ≤ δ under the audit's requires | `Composition/` | ~150 |
| T5 | ‖Ψ_eA − Ψ_eI‖² ≤ 2δ/W | reuses `PermutationOverlap.sum_normSq_sub_eq_card_symmDiff`; new cyclic-interval Δ lemma | ~150 |
| T6 | √progMass ≥ √mass_K(eI) − ‖Ψ_eA − Ψ_eI‖, K = the program's readout | generalise `TopChain`/`TopDist` to (amplitude, word) families; completeness from `c_eval_trace_preserving`; a √ sibling of `born_event_isometry_sub_sq_le` | ~500 |
| T7 | \|√mass_K(eI) − √maskedIdealMass\| ≤ η = 2π·mx·2^-gradBits ≈ 1.7e-6 (option B: put K in the assumption and skip T7) | `Readout/` | ~800 |
| T8 | unmasked exact ideal (W = 1, t = 0) good mass = idealMass, given `Coprime g N`, h·g^d ≡ 1, `hguard` | via `ModularFourier.modular_fourier_sum_eq_ehProb`. Faithfulness lemma; not on the bound's path. | ~250 |
| T9 | `top_outcomes_of_assumption2` replaces `top_outcomes_of_gap` | `TopRow4` | ~150 |

The bound that can be proved is progMass ≥ (√((1−S)·idealMass) − √(2δ/W) − η)². The paper's ε/S becomes √(2ε/S). Its own "≤ ε/S" infidelity is also about 2× low, since 1−(1−x)² ≈ 2x.

At the point (T ≈ 4.754e9, A = 108,490, δ ≈ 168,532, idealMass ≥ 1/6 from `NonzeroSuccess.eh_nonzero_good_event_ge_sixth`):

| maskBits | 26 | 27 | 28 | 29 |
|---|---|---|---|---|
| Bound | 0.112 | 0.124 | **0.130** | 0.129 |

With Δ_N(L) < 2^-36 the bound is 0.135 at maskBits = 28. The additive form (|ΔP| ≤ ‖·‖) never reaches 1/8, so the √ form is needed. A loose δ = 2A+1 gives 0.124, so T3 must keep the cancellation between floor errors (≤ 0) and N-wrap errors (≥ 0).

**(d) Reuse.**

- `QParamSpec/Basis/PureEventDistance` (`born_event_sub_le_sqrt`, `born_event_isometry_sub_sq_le`, `sum_normSq_isometry`); the new √ lemma goes here.
- `QParamSpec/Basis/PermutationOverlap`.
- `Shor/EkeraHastad/{ModularFourier,ModularLabels,NonzeroSuccess,EkeraEndToEnd}`.
- `Shor/ProgramAdapters/BaseComCPTP.c_eval_trace_preserving`.
- `Descent/Passes/{ObsError,TraceNorm}` (`Obs`, `chan_c_eval`, `dualC`, `trace_obs_le`), if T6 is done at density level.
- `RSA2048Residue/Logs.exists_log`.
- The GE2021 `Runway/RwIdeal` pattern.
- History only, to mine and not to restore: `Shor/CFS/EHWeldedA2Transfer.lean` and `EHWeldedAssumption2.lean` (deleted in `d76de297`).

## 5. Resource impact

- **Modular reduction: 0 extra operations per window.** `gLoop4Step` already does the paper's 1.5 additions, 2.5 lookups and 1 phaseup per loop4 iteration (ml.1061), and the VM envelope already includes the `when` branch. Only Clifford data change: trunc's popcount in `cliffBack`, and the enveloped table contents.
- **Item 2: 0 extra quantum operations.** Table contents change; the table size (2^w1 × 32 bits) does not.
- **Instance.** L ≥ N^214 needs |P| = 21,698, that is +58 primes and +0.27% of all per-prime work.
  - Toffoli: header formulas give 37,289 per prime, so +2.16M on 8.07e8 per shot.
  - Runtime ≈ 18.86 d → 18.91 d (I; formalrv-e1 to measure). Peak qubits are unchanged.
  - maskBits = 28 adds 2 H gates.
- **f = 34 alternative:** +1 accumulator bit, ≈ +3.7k physical qubits (I: three blocks per bit, ≈ 998k on the 1M machine), +15 Toffoli per prime.

## 6. Staging plan

1. **Instance inputs (≈ 1 d).**
   - Choose P: 21,698 21-bit primes, windowed prime condition, L ≥ N^214, Δ_N(L) < 2^-33 by random swaps (about 2^33 modmuls).
   - Compute DLW (3e8 logs via per-prime log tables).
   - Set baseH = g^{−d}, shT = 2015, trunc = N≫2015, maskBits = 28.
   - Green: `check_item2`-style transcription at the point (sampled y).
2. **Program text (§3, 0.5 d).** Green: G0 parse modules, `check_audit_layout.py`, the S8 checker.
3. **formalrv-e1 regenerates** `.qppm`/`.qec`/`.sysprog` and reruns the VM points (about 1 h each), sequenced with the lookup-gadget session.
4. **Witness Lean (1–2 d).** Prime chunks, `prod_bound` at N^214, the Δ_N(L) kernel check, the windowed prime condition (chunked gcd), window logs. Green: `#verify_clean`.
5. **G1, then G2, bottom-up (6–10 d).** Green: every touched module, and `#verify_clean` on the rows.
6. **Derivation.** T1–T4 (5–7 d), T5–T6 (4–5 d), T7 (4–6 d, or option B), T8 (2 d), T9 and G3 (1–2 d). Green: `paper_point_satisfies_parsed_requires`, and `PaperPointEndToEnd` with `Assumption2` as its only probabilistic hypothesis.

**Owner decisions.**

- **(a) maskBits.** 26 → 28 (S = 5.6%, against the paper's √ε ≈ 0.6%), forced by the √ transfer. Alternatives: f = 34, proving idealMass ≥ 0.2 (bound 0.159), or lowering the spec's 1/8.
- **(b) L bound.** L ≥ N^{W1} (+58 primes), or the paper's literal N^{m/w1} (ml.1019). The literal form does not guarantee no wraparound.
- **(c) F4 sign.** h = g^{−d} in the witness, or flip k in `outcomes`.
- **(d) Readout.** Option A (exact QFT in the assumption plus T7) or option B (the program's AQFT inside it).
- **(e) The ideal in program units** (T = N≫t), not N-units. Assumption 2 is informal, so this modelling choice needs approval.

The paper is ambiguous in three places:

- the L bound (eq bound-L against ml.1019);
- whether loop1's "combined product" is reduced mod N (ml.933 against 937);
- infidelity "as a chance of failing" (ml.508).

No item requires changing the paper's f, w or ℓ.

## Progress of stage 6

| Date | Theorems | Where | Notes |
|---|---|---|---|
| 2026-10-11 | T2, T3 | `Shor/Program/Gidney2025Residue{CRT,Distance,Deviation}.lean` | δ is the integer `devDelta A T f = A + 1 + ⌊A(T+1)/2^f⌋`; the proved inequality is `2^f·dist ≤ 2^f(A+1) + T(A−1)` |
| 2026-10-11 | T1 | `Audit/Gidney2025/Semantic/Primes/HoareResidueWindowWord.lean`, `Shor/Witness/WindowProductWord.lean` | `window_residues`, `wordX_mod_modN` |
| 2026-10-11 | T4 | `Semantic/Composition/Success/{IdealWord,AccumulatorDeviation}.lean`, `Semantic/Primes/HoareResidueReconstruction.lean`, `Semantic/Validation/PaperPointAccumulator.lean` | for `y < 2^m`; needs `CrtUnits` (finding S12 of the audit), proved at the point; A = 21,696 × 5 = 108,480 and δ = 168,516 there (section 4c's 108,490 and ≈168,532 assumed 21,698 primes); the bound table is unchanged to three digits |
| 2026-10-11 | T5 | `Shor/Program/Gidney2025ResidueInterval.lean`, `Semantic/Composition/Success/MaskedStateDistance.lean` | `wordDist u (eA T u) (eI u) ≤ 2·accDelta/2^maskBits`, on the masked states `wordKet u e = Σ_{y<2^m, s<W} c0·\|y⟩\|e(y,s)⟩` (`c0` is `TopStart`'s amplitude, `\|c0\|² = 1/(2^m·W)`); hypotheses of T4 and no other. The interval bound `\|I_a Δ I_b\| ≤ 2·devNum T a b` holds for every length; `2^maskBits ≤ trunc` (conjunct 11) is used only to make the labels of one state distinct |
| 2026-10-11 | T6 | `QParamSpec/Basis/PureEventSqrt.lean`, `Semantic/Composition/Success/{TopFamChain,TopFamComplete,TopWordMass}.lean`, `Semantic/Validation/PaperPointMaskedState.lean` | `√progMass ≥ √(wordMass u (eI u)) − √(wordDist u (eA T u) (eI u))`. `wordMass u e` is `progMass` with the word left free (`progMass T u = wordMass u (eA T u)` by `rfl`), so `mass_K(eI)` is `wordMass u (eI u)`. Proved for any two words and any event on the readout words (`sqrt_wordMassOn_sub_le`); it needs `TopNum u` and a context for the callees' rows, nothing about the words. The readout is complete on every family of labels with clear discrete-log band and records (`fam_complete`: `c_eval_trace_preserving` on the measured accumulator and the two readouts, unitarity of the gradient preparation; no property of the readout phases is used). With T5: `√progMass ≥ √(wordMass eI) − √(2·accDelta/2^maskBits)`; at the point the loss is `√(2·168516/2^28) ≤ 0.0355` and no hypothesis is left. `TopChain3.chain_inv` is `TopFamChain.fam_chain_inv` at the program's family; making it a corollary rebuilds the 16 modules above `TopChain3` and is left to the lane |
| 2026-10-11 | T7, exact part | `Semantic/Readout/Fourier/QftReadPhaseKernel.lean`, `Semantic/Composition/Success/TopQftKernel.lean` | with `w ≤ g` the parsed phase is the Fourier kernel: `term Q u = 2^(g-1-u)·(r mod 2^(u+1))`, `2^w·P = 2^g·x·r` up to a multiple of `2^(g+w)`, `qφ Q r f = exp(2πi·x·r/2^w)/√(2^w)`. The record word is the frequency itself, which is finding S14 of the audit: the `outcomes` event tests its bit reversal |
| 2026-10-11 | S12 and S14 of the audit, Lean side | `Semantic/Primes/HoareResidueReconstruction.lean`, `Semantic/Composition/Success/{AccumulatorDeviation,MaskedStateDistance,TopWordMass}.lean`, `Semantic/Composition/Top/{TopOutcome,TopDist,TopDist2}.lean`, `Semantic/Validation/PaperPoint{Requires,Accumulator,MaskedState}.lean`, `Resource/Logical/Witnesses/ResourceWitnessConjuncts.lean`, `Semantic/Readout/Outcomes/OutcomesChain.lean`, `Audit/Semantic/Shared/{Composition/ShorSucceedsWithBoundedProbability,Readout/Outcomes/TrivialCircuitFailsTheOutcomesColumn}.lean` | The parsed `requires` has 65 conjuncts. The last one is `crtClause`, and `holds_crtClause_iff` reads it as `CrtUnits`; `crtUnits_of_top` derives `CrtUnits T (u "P")` from the parsed `requires`, so T4–T6 have forms with no hypothesis on the tables (`eA_near_eI_of_top`, `eA_near_eI_on_S2_of_top`, `wordDist_eA_eI_le_of_top`, `sqrt_progMass_ge_of_top`, `progMass_ge_sq_of_top`); the forms with `hcrt : CrtUnits …` are kept (`eA_near_eI_of_crtUnits`, `eA_near_eI_on_S2`, `wordDist_eA_eI_le`, `sqrt_progMass_ge_of_crtUnits`, `progMass_ge_sq_of_crtUnits`). The conjunct holds at the six-prime witness (`adm_crtUnits`) and at the paper point (`paper_point_crtUnits`, now in `PaperPointRequires`). The event is at the record words: `goodM u M = EHGoodPair (mx − my) my ehLogD (M % 2^mx) (M / 2^mx) ∧ M % 2^mx ≠ 0`, and `t_source_event_iff`, `t_source_outcome_iff`, `top_outcome_iff` state it with no `bitReverseVal`. `top_outcomes_of_gap` and the theorems above it keep their structure and the hypothesis `Assumption2Gap` |
| 2026-10-11 | T9; T7's general lemma | `Semantic/Composition/{Success/TopAssumption2,Top/TopRow4}.lean`, `Semantic/Compilation/{TopSemantic,ArtifactMeetsSpec,ArtifactMeetsSpecCT,EndToEnd,PrintedSpec}.lean`, `Semantic/Validation/PaperPointEndToEnd.lean`, `QParamSpec/Basis/AdaptiveReadout.lean` | §4b as written: `kappa`, `maskedIdealMassOn`/`maskedIdealMass`, `maskShare`, `Assumption2 u : (1 − S)·idealMass u ≤ maskedIdealMass u`. T7 is the named statement `ReadoutGap u : √(maskedIdealMass u) − readoutEta u ≤ √(wordMass u (eI u))`, `readoutEta u = 2π(mx+my)/2^gradBits`. T9: `sqrt_progMass_ge_of_assumption2 : √((1 − S)/6) − readoutEta u − √(2·accDelta u/2^maskBits) ≤ √(progMass T u)`, `progMass_ge_of_margin`, `progMass_ge_eighth_of_assumption2` (under `SuccessMargin u`). `top_outcomes_of_assumption2` replaces `top_outcomes_of_gap`; the top theorems take `Assumption2 u`, `ReadoutGap u`, `SuccessMargin u`; `Assumption2Gap` is deleted. At the point: `paper_point_margin_13`, `paper_point_margin`, `paper_point_success_mass : 13/100 ≤ progMass TR uP` under `Assumption2 uP` and `ReadoutGap uP`. T7's general lemma (the design's item (c)) is proved: `kern w c r x`, the amplitude of `w` adaptive stages with phase table `c`; `kern_iso` (isometry for unit phases), `kern_dist` (operator distance at most `Σ_u ε u`), `two_register` |

| 2026-10-11 | T7, the readout part | `QParamSpec/Basis/AdaptiveReadout.lean`, `Semantic/Readout/Fourier/QftReadPhaseBanded.lean`, `Semantic/Composition/Success/{TopQftKernel,TopReadoutGap}.lean` | `kern_eq_prod` (the kernel as a product over its stages), `fourierK w r x = exp(2πi·(x mod 2^w)·r/2^w)/√(2^w)`, `normSq_exp_sub_exp_le`. For every `g ≥ 1`: `ω_P_eq_kern : ω(P Q 0 x)/√(2^w) = kern w (stageC Q) Q.r x` with `stageC Q u p = ω(a u)` at the earlier outcomes `p`; `stageC_eq` (the stage phase is `exp(2πi·turn g u p)`, `turn g u p = Σ_{1≤d<min(g,u+1)} p_{u-d}/2^(d+1)`), `turn_gap`, `stageC_gap : |stageC Q u p − stageC {Q with g := G} u p|² ≤ (2π/2^g)²` for `G ≥ g`; `kern_exact` (with `G ≥ w` the kernel is `fourierK w`); `readout_fourier_distLe : DistLe (kern w (stageC Q)) (fourierK w) w (w·2π/2^g)`; `two_readout_dist`. At the top: `qφ_eq_kern`, `ampK_eq_kern` (the branch weight is the amplitude times the two kernels at `M % 2^mx`, `M / 2^mx`), `top_readout_dist` (the two readouts are within `readoutEta u` of `fourierK mx`, `fourierK my` on every joint input) |

| 2026-10-11 | T7 | `Semantic/Composition/Success/TopReadoutGap.lean`, `QParamSpec/Basis/AdaptiveReadout.lean` | `readoutGap_of_top (hFL : 1 ≤ FL) : ReadoutGap u` from the parsed `requires` (`TopNum u`; `2^maskBits ≤ trunc ≤ 2^f`, `trunc = Mtrunc(modN, shT) ≥ 1`). Labels: `xw_Q1_mz : xw (Q1 u) (mzOut (vM u) (L2 u y e)) = y % 2^mx`, `xw_Q2_mz : xw (Q2 u) (qπ (Q1 u) r (mzOut (vM u) (L2 u y e))) = y / 2^mx` for `y < 2^m`, `labK_congr` (the label after the readouts does not read the exponent, over `mzOut_congr`), `labK_rec` (it holds the accumulator word on the records `mzB u + k`). Item (b): `wordVec_normSq_classes` (for a word below `T ≤ 2^(f+1)`, `Σ_i |wordVec u e M i 0|² = Σ_{e0 < T} |Σ_{x ∈ S2 u, e x = e0} c0 u · kern mx (stageC (Q1 u)) (M % 2^mx) (x.1 % 2^mx) · kern my (stageC (Q2 u)) (M / 2^mx) (x.1 / 2^mx)|²`, by `sum_normSq_fam_classes` and `AdaptiveReadout.sum_normSq_classes`). Class forms: `psiW u e e0 x1 x2 = Σ_{s < 2^maskBits} [e (x1 + 2^mx·x2, s) = e0]·c0 u`, `class_sum_eq`, `wordMassOn_eq_class`, `maskedIdealMassOn_eq_class` (`fourier_pair_eq_kappa`), `psiW_sum_le` (total squared norm one, from `2^maskBits ≤ tModN u`). Item (e): `AdaptiveReadout.sqrt_classMass_sub_le` with `top_readout_dist` |
| 2026-10-11 | second pass: the top theorems | `Semantic/Composition/Top/{TopRow4,TopNonvacuous}.lean`, `Semantic/Compilation/{TopSemantic,ArtifactMeetsSpec,ArtifactMeetsSpecCT,EndToEnd,PrintedSpec}.lean`, `Semantic/Validation/PaperPointEndToEnd.lean` | `ReadoutGap` is dropped from every signature: the top theorems take `Assumption2 u` and `SuccessMargin u`; `paper_point_success_mass (hA2 : Assumption2 uP) : 13/100 ≤ progMass TR uP`; `paper_point_meets_spec_e2e`, `paper_point_instantiates`, `paper_point_meets_printed_spec` take `Assumption2 uP` |
| 2026-10-11 | T8 | `Semantic/Composition/Success/TopAssumption2Faithful.lean` | `maskedIdealMass_unmasked : maskedIdealMass u = idealMass u` under `maskBits = 0`, `shT = 0`, `mx + my = m`, `my ≤ mx`, `Coprime baseG modN`, `1 < modN`, `baseH·baseG^ehLogD % modN = 1`, `ehLogD < 2^(mx − my)` and the order guard `∀ t < 2^mx + ehLogD·(2^my − 1), t = 0 ∨ baseG^t % modN ≠ 1`; `maskedIdealMass_fibres_unmasked` is the identity for one frequency word (`ModularFourier.modular_fourier_sum_eq_ehProb`, the unit label as the residue `g^a·h^b mod N`, the amplitudes as conjugates) |

T7, T8 and T9 are proved. The top theorems' hypotheses beyond the parsed `requires` are the paper's `Assumption2 u` and the numeric `SuccessMargin u` (proved at the paper point). Nothing of stage 6 is open.

**What T5–T6 change for T7–T9.**

- **The event is a parameter.** T6 holds for every event on the two readout words (`wordMassOn good`). T7 should be stated the
  same way, `|√(wordMassOn good u (eI u)) − √(maskedIdealMassOn good u)| ≤ η`, with
  `maskedIdealMassOn good u = Σ_{e < tModN u} Σ_{M < 2^(mx+my)} [good M]·‖Σ_{(y,s) ∈ S2 u} [eI u (y,s) = e]·κ(y, M)‖² / (2^(2m)·2^maskBits)`
  and `κ(y, M) = exp(2πi((y % 2^mx)·(M % 2^mx)/2^mx + (y / 2^mx)·(M / 2^mx)/2^my))`, the kernel `qφ_kernel` gives at full precision.
  Only the assumption, T8 and T9 need the event at the frequencies. Finding S14 of the audit is decided and installed
  (2026-10-11): `goodM` tests the two record words as recorded. With the earlier event (bit-reversed words) `Assumption2` was false.
- **η.** Each readout drops, at stage `u`, a rotation of at most `2π·2^(−g)`, so the bound to prove is `η = 2π·(mx + my)·2^(−gradBits)`
  (1.87e-6 at the point), not `2π·mx·2^(−gradBits)`; the table of §4c is unchanged to three digits.
- **What T7 rests on.** (a) done: `wordMassOn_eq_sum`, `wordVec`, `fam_complete`. (b) the closed form of a branch: two members land
  on one output label exactly when their words agree (the readouts overwrite the exponent band, the measured accumulator records
  the word), so `‖wordVec u e M‖² = Σ_{e0} |Σ_{(y,s): e(y,s) = e0} c0·qφ₁·qφ₂|²`; the data words the two readouts see are
  `y % 2^mx` and `y / 2^mx`. (c) a general lemma on adaptive phase readouts (new module beside `Shor/EkeraHastad/ModularFourier`):
  amplitudes `A_φ(r) = 2^(−w/2)·Σ_x ψ(x)·exp(i·Σ_u x_{w−1−u}·(π·r_u + φ_u(r_0 … r_{u−1})))` satisfy `Σ_r |A_φ(r)|² = Σ_x |ψ(x)|²`
  and `Σ_r |A_φ(r) − A_φ'(r)|² ≤ (Σ_u sup|φ_u − φ'_u|)²·Σ_x |ψ(x)|²`, by induction on `w`, peeling the first measured bit, with `ψ`
  vector-valued for the spectators. An entrywise bound on the phases is not enough: it loses a factor `2^(w/2)`. (d) the truncated
  stage against the exact one: `term_eq` gives the exact word; the dropped part is `((r mod 2^(u+1)) mod 2^(u+1−g))/2^(u+1) < 2^(−g)`.
  (e) the two readouts in sequence. Estimate unchanged (about 800 lines); (c) is the bulk.
- **T9.** With `hA : (1 − S)·idealMass u ≤ maskedIdealMass u` and T7, `progMass_ge_sq_of_top` gives
  `progMass ≥ (√((1 − S)·idealMass) − η − √(2δ/W))²`; at the point `paper_point_sqrt_loss` bounds the last term by 0.0355.
- **Not done.** `TopChain3.chain_inv`, `TopChain2.mz_off_*` and the body of `TopDist.branch_trace` are instances of
  `fam_chain_inv`, `mzOut_high`/`mzOut_low` and `fam_branch_trace`; restating them as corollaries removes about 200 duplicated
  proof lines and rebuilds the 16 modules above `TopChain3` (about 11 minutes in the last full build).

