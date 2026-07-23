/-
  FormalRV.Audit.GidneyEkera2021.CosetDeviationVsPaper
  ════════════════════════════════════════════════════════════════════════════
  FAITHFULNESS CHARACTERIZATION: our success-bound deviation `ε` vs GE2021's approximate-arithmetic deviation.

  Our from-|0…0⟩ success bound carries a deviation term (`ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`,
  EHMulFoldTwoBase.lean:296):

    ε = (nY+nX) · √(4 · ((∑ₑ‖c e‖²) · (2·mulNumWin bits wMmax / 2^cm)))          [our ε]

  bounding `pmDist(uc_eval(oracle)·idealState, exact EH-target)` — the trace-ish distance between the real
  oracle's output and the exact ideal target.  This file CHARACTERIZES how `ε` relates to GE2021's deviation
  analysis, and formalizes the ONE genuinely-provable connection (the composition-shape gap).  A false
  equivalence is NOT claimed; the honest verdict is a MODELING DIFFERENCE plus a provable composition
  over-estimate.

  ───────────────────────────────────────────────────────────────────────────
  §1 WHAT OUR ε MODELS (traced to source).
  - The distance: `pmDist(real oracle output, exact EH-target ideal state)` (EHMulFoldTwoBase.lean:305-313).
  - The source of `2·mulNumWin/2^cm`: the COSET-REPRESENTATION wrap error
    (`cosetBandStateTwoAtMul_jointWrapBad2_mass_le`, EHMulTwoCoset.lean:772): the Born weight of the "bad set"
    of coset-window edge-wrapping representatives in `cosetWindow (2^bits) N cm`.  `2^cm` = coset window size
    (larger `cm` ⟹ smaller error); `mulNumWin` = number of lookup-additions per pass; the leading `2` = the
    union of accumulator-wrap and multiplicand-wrap bad sets (`jointWrapBad2`).
  - Composition: `(nY+nX)` (= the number of exponent-window passes) is OUTSIDE the √ — subadditive over passes
    via `pmDist_triangle` (a √ of the per-pass classical deviation is taken PER PASS, then summed).

  §2 GE2021's DEVIATION (main.tex:741-758, estimate_costs.py:174-175).
  - Per-addition: `≤ n/(c_sep·2^c_pad)` (main.tex:741) — CITED to `gidney2019approximatepermutation`, NOT proven
    in-paper.  `c_pad` unifies the coset padding AND the oblivious-carry-runway length (main.tex:653: "identical
    error mechanisms, namely unwanted carries into the extra qubits"); `c_sep` = runway separation (register
    split into `⌈n/c_sep⌉` pieces).
  - Composition: SUBADDITIVE over lookup additions (main.tex:742): total classical deviation `≤ (# lookup adds)
    · (per-add)`, then ONE trace conversion `2·√(total)` (main.tex:757; `4·√(inner_loop·pieces/2^pad)` in
    estimate_costs.py:175).

  §3 STRUCTURAL COMPARISON (three hypotheses, verified/refuted).
  (H1 — CONFIRMED) Our ε is LOOSER than the paper's composition by ~`√(nY+nX)`: we convert to trace distance
    PER PASS (`√` per pass) then sum via the triangle inequality, whereas the paper sums the classical
    deviations FIRST then takes a SINGLE `√`.  With per-pass classical deviation `D`, ours is `(nY+nX)·√(4D)`
    while the paper-shape single-`√`-over-total is `2·√((nY+nX)·D)`; the ratio is `√(nY+nX)`.  This is
    `singleSqrtTotal_le_ourComposition` below — PROVEN.
  (H2 — CONFIRMED) Our `mulNumWin/2^cm` corresponds to the paper's `(count)/2^c_pad` (the COSET-PADDING part:
    `2^cm ↔ 2^c_pad`, `mulNumWin ↔ lookup-add count`).  BUT the paper's `n/(c_sep·2^c_pad)` also carries the
    `n/c_sep` CARRY-RUNWAY factor, which OUR oracle OMITS.
  (H3 — CONFIRMED) Our oracle uses the EXACT Cuccaro adder (`cuccaroAdder`; provably exact modular addition),
    NOT an approximate oblivious-carry-runway adder.  So its ONLY approximation source is the coset
    representation (`cm`); there is NO carry-runway (`c_sep`) deviation.  Our approximate-arithmetic model is a
    SUBSET of the paper's (coset-padding only).

  §4 VERDICT: (c) a MODELING DIFFERENCE, with a provable composition sub-connection — NOT (b) the same quantity.
  - Our ε and the paper's deviation bound DIFFERENT physical approximations: ours the coset-representation wrap
    (exact adder, `cm` only); the paper's the coset + oblivious-carry-runway wrap (`c_pad` unified, `c_sep`
    pieces).  We do NOT assert `ε = paper deviation` — that would be false.
  - What IS honestly connectable and formalized: the COMPOSITION SHAPE.  Our `(nY+nX)·√(4D)` is a valid
    OVER-ESTIMATE of the paper-style single-`√`-over-total-classical-deviation `2·√((nY+nX)·D)` of the SAME
    coset-deviation quantity `D` — looser by `√(nY+nX)`.  This over-estimate is `singleSqrtTotal_le_ourComposition`.
  - HONEST RESIDUAL: this connection is over OUR coset-deviation `D` only; it does NOT bridge the carry-runway
    (`c_sep`) term the paper's model carries and ours omits.  Whether the exact-adder-coset-only model is
    "more faithful" or "a different regime" than the paper's approximate-adder model is a modeling choice, not
    a theorem — documented, not claimed either way.
  - RELATED (the runway side, separately): GE2021's oblivious-carry-runway deviation is tied to a BUILT runway
    adder circuit in `CosetDeviationCircuitTied.lean` (`ge2021_coset_deviation_circuit_tied`) — a DISTINCT
    audit thread on the `c_sep`/runway mechanism, not the coset-window deviation our success-bound `ε` bounds.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
namespace FormalRV.Audit.GidneyEkera2021.CosetDeviationVsPaper

open scoped Real

/-- **★ (H1, formalized) The composition-shape gap: our per-pass-√ deviation OVER-ESTIMATES the paper-style
    single-√-over-total.**  For per-pass classical deviation `D ≥ 0` and `t ≥ 1` passes, the paper-shape
    trace-distance `2·√(t·D)` (one `√` over the subadditively-composed total classical deviation `t·D`,
    main.tex:757) is `≤` our composition `t·√(4·D)` (a `√` PER PASS — `√(4D) = 2√D` per pass — summed over `t`
    passes via `pmDist_triangle`).  The gap factor is exactly `√t = √(nY+nX)`: our bound is looser, a valid
    over-estimate.  Pure `Real` inequality (`2√(tD) ≤ t·√(4D) ⟺ 2√t·√D ≤ 2t√D ⟺ √t ≤ t ⟺ t ≥ 1`).

    NB this compares COMPOSITION shapes of the SAME coset-deviation quantity `D`; it does NOT bridge the
    carry-runway (`c_sep`) term the paper's model carries and our exact-adder model omits (§4). -/
theorem singleSqrtTotal_le_ourComposition (t : ℕ) (D : ℝ) (hD : 0 ≤ D) (ht : 1 ≤ t) :
    2 * Real.sqrt ((t : ℝ) * D) ≤ (t : ℝ) * Real.sqrt (4 * D) := by
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) ≤ (t : ℝ) := by linarith
  have e1 : 2 * Real.sqrt ((t : ℝ) * D) = Real.sqrt (4 * ((t : ℝ) * D)) := by
    rw [show (4 : ℝ) * ((t : ℝ) * D) = 2 ^ 2 * ((t : ℝ) * D) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have e2 : (t : ℝ) * Real.sqrt (4 * D) = Real.sqrt ((t : ℝ) ^ 2 * (4 * D)) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2), Real.sqrt_sq htpos]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  nlinarith [hD, htR, htpos, mul_nonneg hD (sub_nonneg.mpr htR),
    mul_nonneg (mul_nonneg htpos hD) (sub_nonneg.mpr htR)]

#verify_clean FormalRV.Audit.GidneyEkera2021.CosetDeviationVsPaper.singleSqrtTotal_le_ourComposition

end FormalRV.Audit.GidneyEkera2021.CosetDeviationVsPaper
