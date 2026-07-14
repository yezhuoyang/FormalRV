/-
  FormalRV.Shor.CFS.EHWeldedDeviantSplit — the additive deviant/nondeviant mass split of the ACTUAL
  welded good-pair probability, and the resulting NARROWED reduction of the empirical masking obligation
  `WeldedGidneyAssumption2Plus.degradation`.

  ⚠⚠ AUXILIARY / AUDIT HELPER — NOT THE CANONICAL MASKING ROUTE (paper-alignment note).  This file
  decomposes the FINAL (post-IQFT) Born marginal of the welded circuit into deviant/nondeviant/cross
  sub-masses.  That decomposition is algebraically valid and kernel-clean, but it is NOT Gidney's proof
  architecture.  In Gidney 2025 (arXiv:2505.15917, §§ around eq. lines 476–505, 784–815) the masking
  argument is a STATE-OVERLAP / INFIDELITY argument on the PRE-MEASUREMENT state (before the period-finding
  IQFT/measurement): the ACTUAL masked accumulator state and the IDEAL masked accumulator state differ by a
  window-overlap infidelity `≤ ε/S`, and Gidney's "Assumption 2" (an EXPLICIT empirical/modeling assumption,
  main.tex ~line 785 — NOT proved in the paper) converts that state infidelity into a good-outcome
  probability degradation `(1 − pDeviant)`, with `pDeviant ≤ S + ε/S` minimized to `≤ 2√ε`.  The EH
  good-pair PROBABILITY then comes from Ekerå–Håstad Lemma 7 on the IDEAL state (1702.00249 §§ lines
  453–671): amplitudes grouped by the third-register value `e = x + b·d`, the fibre rewritten as a
  one-variable `b`-sum, then a good-pair phase bound + Cauchy–Schwarz.

  Consequently the `hres : 0 ≤ ehWeldedDeviantGoodMass + ehWeldedCrossGoodMass` premise below is a PROOF
  ARTIFACT of this final-marginal decomposition, NOT an obligation the paper incurs.  The canonical route
  (state infidelity + ideal-state Lemma 7 + Assumption 2) is pursued elsewhere; keep this file only as an
  audit/decomposition helper and a home for the reusable `normSq_coherentSum_dev_split` /
  `normSq_perturbation_nonneg` algebra.

  Motivation (honest scoping).  The full discharge of `WeldedGidneyAssumption2Plus.degradation`
  (`(1 − pDeviant)·ehPlusLemma7Expr ≤ ehWeldedGoodPairProbPlus`) is BLOCKED by two independent obstructions,
  neither of which is present in the repository:
    (A1) the Ekerå–Håstad Lemma-1/2 Gauss-sum / canonical-phase identity that would turn the welded coherent
         branch sum `∑ ehBranchCoeff` (a PRODUCT of two IQFT kernels in the input variables `(x,y)` against
         the outcomes `(j,k)`) into the ideal single-variable centered phase `∑_b exp(…(b−2^{ℓ-1})c…)`; and
    (A2) the PROVABLY NONZERO masking/truncation deviation of the welded oracle readout from the ideal EH
         target (`SelectTruncEHModexp.selectTruncEHModexpOf_seed_deviation`), whose conversion into a
         probability degradation is Gidney's empirical Assumption 2.

  What this file DOES do — an exact, kernel-clean ALGEBRAIC decomposition and a strict narrowing:
    • For an ARBITRARY branch predicate `dev`, it splits the coherent branch-fibre sum
      `ehWeldedGoodPairProbPlus` into three CONCRETE `Finset.filter`-defined sub-masses:
        `ehWeldedNondeviantGoodMass` + `ehWeldedDeviantGoodMass` + `ehWeldedCrossGoodMass`
      (the last an EXPLICITLY carried interference cross term — NOT dropped; `normSq(z+w) ≠ normSq z + normSq
      w`).  This is pure algebra (`Finset.sum_filter_add_sum_filter_not` + `Complex.normSq_add`), no new axioms.
    • It instantiates `dev` with `EHUnmaskedDeviantBranch`, a predicate tied to the PROVEN, INPUT-SIDE readout
      deviation (`0 < modDev … (mask-free oracle readout)`), NOT to the measured outcome `(j,k)` — the latter
      would be circular (cf. `EKERA_OBLIGATIONS_NARROWING.md`).
    • It REDUCES `WeldedGidneyAssumption2Plus.degradation` to exactly TWO explicit, concrete premises: the
      nondeviant-mass floor `(1 − pDeviant)·ehPlusLemma7Expr ≤ ehWeldedNondeviantGoodMass` (this is where the
      still-open (A1)+(A2) content lives, now localized to the NONDEVIANT sub-mass) and the residue-sign
      premise `0 ≤ ehWeldedDeviantGoodMass + ehWeldedCrossGoodMass` (the deviant mass is `≥ 0` but the cross
      term can be negative, so the SIGN of their sum is the honest residue).

  ⚠ MASK-SHIFT FIX (reviewer P1).  The deviant predicate MUST use the MASK-FREE readout.  By
  `selectTruncEHModexpOf_seed_readout`, the welded oracle readout on mask seed `s` is
  `s + truncCleanReadout … (x+d·y)`; a predicate that measures the deviation of the RAW readout on the
  branch's seed `s` counts the deliberate mask shift `s` itself as "deviation" (wrong).  `EHUnmaskedDeviantBranch`
  therefore evaluates at seed `0` (mask-free), giving exactly `truncCleanReadout … (x+d·y)` — the quantity
  `selectTruncEHModexpOf_seed_deviation` (proven at `s=0`) bounds; see the bridge lemma
  `ehBranch_unmasked_readout_eq_truncCleanReadout` (which consumes `_seed_readout`) and the mask-subtraction
  identity `ehBranch_masked_readout_sub_seed_eq_truncCleanReadout` (`readout(s) − s = truncCleanReadout`).
  The earlier seed-`s` `EHDeviantBranch` was DELETED (mask double-count bug), not relabelled.

  Cross-term handle.  `normSq_perturbation_nonneg` (Cauchy–Schwarz `|Re z| ≤ ‖z‖`) yields the SOUND floor
  `0 ≤ ehWeldedCrossPenalty + ehWeldedDeviantGoodMass + ehWeldedCrossGoodMass`, i.e. the residue is
  `≥ −ehWeldedCrossPenalty` (the interference magnitude).  ⚠ This does NOT discharge the `hres : 0 ≤ …`
  premise, and it is NOT a degradation path: since `ehWeldedNondeviantGoodMass` is a SUB-component of the
  welded probability, subtracting a positive penalty from the ideal floor would only RAISE the obligation.

  We do NOT claim the discharge itself, we do NOT touch Lemma 2 or resource counting, and we do NOT
  instantiate outcome-dependent phases.  No `sorry`/`admit`/`native_decide`/new axioms.
-/
import FormalRV.Shor.CFS.EHWeldedGoodPair

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.BQAlgo
open scoped BigOperators

/-! ## §1. Generic per-fibre coherent-sum split (`normSq(∑) = normSq(non)+normSq(dev)+cross`). -/

/-- **Generic per-fibre split.**  For a finite set `S`, a decidable branch predicate `dev`, and a
    complex-valued amplitude `f`, the squared modulus of the FULL coherent sum decomposes into the squared
    moduli of the nondeviant and deviant coherent sub-sums PLUS the real interference cross term.  Pure
    `Finset.sum_filter_add_sum_filter_not` + `Complex.normSq_add`; the cross term is carried explicitly. -/
theorem normSq_coherentSum_dev_split {α : Type*} (S : Finset α) (dev : α → Prop) [DecidablePred dev]
    (f : α → ℂ) :
    Complex.normSq (∑ a ∈ S, f a)
      = Complex.normSq (∑ a ∈ S.filter (fun a => ¬ dev a), f a)
        + Complex.normSq (∑ a ∈ S.filter dev, f a)
        + 2 * ((∑ a ∈ S.filter (fun a => ¬ dev a), f a)
            * (starRingEnd ℂ) (∑ a ∈ S.filter dev, f a)).re := by
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not S dev f,
    add_comm (∑ a ∈ S.filter dev, f a) (∑ a ∈ S.filter (fun a => ¬ dev a), f a)]
  rw [Complex.normSq_add]

/-- **Generic per-fibre perturbation nonnegativity (Cauchy–Schwarz cross-term floor).**  The
    `Complex.normSq_add`-expansion residue `2‖n‖‖d‖ + ‖d‖² + 2·Re(n·conj d)` is nonnegative: the
    destructive interference cross term `2·Re(n·conj d)` can never fall below `−2‖n‖‖d‖` (Cauchy–Schwarz
    `|Re z| ≤ ‖z‖`), so the residue stays `≥ ‖d‖² ≥ 0`.  Pure Mathlib.  This is the reusable quantitative
    bound on the deviant/nondeviant interference magnitude. -/
theorem normSq_perturbation_nonneg (n d : ℂ) :
    0 ≤ 2 * ‖n‖ * ‖d‖ + Complex.normSq d + 2 * (n * (starRingEnd ℂ) d).re := by
  have h1 := Complex.normSq_nonneg d
  have h4 : ‖n * (starRingEnd ℂ) d‖ = ‖n‖ * ‖d‖ := by
    rw [Complex.norm_mul, Complex.norm_conj]
  have h2 := Complex.abs_re_le_norm (n * (starRingEnd ℂ) d)
  rw [h4, abs_le] at h2
  nlinarith [h1, h2.1]

/-! ## §2. The three concrete sub-masses (nondeviant, deviant, cross). -/

/-- **Nondeviant good mass.**  Same coherent branch-fibre sum as `ehWeldedGoodPairProbPlus_branch_fibre_sum`,
    but the per-fibre coherent sum is restricted to the NONDEVIANT branches (`¬ dev a`).  A concrete
    `Finset.filter`-defined sub-mass, `≥ 0`. -/
noncomputable def ehWeldedNondeviantGoodMass (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (dev : EHBranch (ℓ + m) ℓ → Prop)
    [DecidablePred dev] (amp : ℕ → ℂ) (W : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then
      ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)),
        if rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP) (ℓ + m) i.val = j.val
            ∧ rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP + (ℓ + m)) ℓ i.val = k.val then
          Complex.normSq (∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
              (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val
                ∧ ¬ dev a),
            ehBranchCoeff (ℓ + m) ℓ amp W a)
        else 0
    else 0

/-- **Deviant good mass.**  As above, but the per-fibre coherent sum is restricted to the DEVIANT branches
    (`dev a`).  A concrete `Finset.filter`-defined sub-mass, `≥ 0`. -/
noncomputable def ehWeldedDeviantGoodMass (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (dev : EHBranch (ℓ + m) ℓ → Prop)
    [DecidablePred dev] (amp : ℕ → ℂ) (W : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then
      ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)),
        if rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP) (ℓ + m) i.val = j.val
            ∧ rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP + (ℓ + m)) ℓ i.val = k.val then
          Complex.normSq (∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
              (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val
                ∧ dev a),
            ehBranchCoeff (ℓ + m) ℓ amp W a)
        else 0
    else 0

/-- **Cross (interference) good mass.**  The EXPLICITLY carried interference term between the nondeviant and
    deviant coherent sub-sums, per good fibre: `2·Re((∑nondev)·conj(∑dev))`.  This is NOT dropped — the
    deviant and nondeviant branches can land in the SAME fibre and interfere; its SIGN is not fixed. -/
noncomputable def ehWeldedCrossGoodMass (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (dev : EHBranch (ℓ + m) ℓ → Prop)
    [DecidablePred dev] (amp : ℕ → ℂ) (W : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then
      ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)),
        if rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP) (ℓ + m) i.val = j.val
            ∧ rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP + (ℓ + m)) ℓ i.val = k.val then
          2 * ((∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
              (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val
                ∧ ¬ dev a),
            ehBranchCoeff (ℓ + m) ℓ amp W a)
            * (starRingEnd ℂ) (∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
              (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val
                ∧ dev a),
            ehBranchCoeff (ℓ + m) ℓ amp W a)).re
        else 0
    else 0

/-! ## §3. The additive deviant/nondeviant mass split (pure algebra). -/

/-- **★★★ ADDITIVE DEVIANT/NONDEVIANT MASS SPLIT.**  For ANY decidable branch predicate `dev`, the ACTUAL
    welded good-pair probability decomposes EXACTLY into the nondeviant mass, the deviant mass, and the
    explicit interference cross mass.  Pure algebra: unfold `ehWeldedGoodPairProbPlus_branch_fibre_sum`,
    then apply `normSq_coherentSum_dev_split` fibre-by-fibre (with `Finset.filter_filter` to combine the
    two-level filters).  No EH-phase reference, no masking assumption, no new axioms. -/
theorem ehWeldedGoodPairProbPlus_deviant_split (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (dev : EHBranch (ℓ + m) ℓ → Prop) [DecidablePred dev]
    (amp : ℕ → ℂ) (W : ℕ) :
    ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
      = ehWeldedNondeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev amp W
        + ehWeldedDeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev amp W
        + ehWeldedCrossGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev amp W := by
  rw [ehWeldedGoodPairProbPlus_branch_fibre_sum P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      hnumP hw hbits haccBits h2t hℓ amp W]
  unfold ehWeldedNondeviantGoodMass ehWeldedDeviantGoodMass ehWeldedCrossGoodMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  split_ifs with hgood
  · -- good pair: split the fibre sum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with hfib
    · -- in fibre: the generic coherent-sum split + filter_filter
      rw [normSq_coherentSum_dev_split ((ehBranchSet (ℓ + m) ℓ W).filter
            (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val))
          dev (ehBranchCoeff (ℓ + m) ℓ amp W),
          Finset.filter_filter, Finset.filter_filter]
    · ring
  · ring

/-! ## §4. The deviant predicate tied to the PROVEN input-side readout deviation. -/

/-- **Deviant branch predicate (input-side, non-circular, UNMASKED).**  A branch `a = (x,y,s,j,k)` is
    DEVIANT iff the CLEAN (mask-free, seed `s := 0`) welded oracle readout deviates from the ideal EH
    target: `0 < modDev N (ehCfsTarget g (g^d%N) N x y) (cleanReadout · 2^t)`.

    ⚠ CRITICAL FIX (vs. the earlier buggy `EHDeviantBranch`, deleted): the seed argument is `0`, NOT the
    branch's mask seed `a.2.2.1`.  By `selectTruncEHModexpOf_seed_readout`, the oracle readout on seed `s`
    is `s + truncCleanReadout … (x + d·y)` — so feeding `a.2.2.1` would count the deliberate MASK SHIFT `s`
    itself as "deviation."  Seeding at `0` gives exactly `truncCleanReadout … (x + d·y)`, the mask-free
    combined-exponent value (see `ehBranch_unmasked_readout_eq_truncCleanReadout`).

    References ONLY `(x,y)` and the mask-free oracle output — not the seed `s`, not the outcome `(j,k)` — so
    it is non-circular AND seed-independent (the value deviation is a property of the exponent, not the
    mask).  It is exactly the quantity bounded by `selectTruncEHModexpOf_seed_deviation` (proven at `s=0`). -/
noncomputable def EHUnmaskedDeviantBranch (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (a : EHBranch (ℓ + m) ℓ) : Prop :=
  0 < modDev N (EHCfsTarget.ehCfsTarget g (g ^ d % N) N a.1.val a.2.1.val)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat
            (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              (a.1.val + 2 ^ (ℓ + m) * a.2.1.val) 0)) * 2 ^ t)

noncomputable instance (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) :
    DecidablePred (EHUnmaskedDeviantBranch P ainvssOf numP w bits numWin g N ℓ m d M accBits t) :=
  fun _a => Classical.propDecidable _

/-- **Bridge: the mask-free (seed = 0) welded readout is exactly `truncCleanReadout`.**  Consumes
    `selectTruncEHModexpOf_seed_readout` at seed `s = 0`, window `W = 1`: the readout is
    `0 + truncCleanReadout … (x + d·y) = truncCleanReadout … (x + d·y)`.  This is the lemma that identifies
    the readout inside `EHUnmaskedDeviantBranch` with the mask-free combined-exponent value that
    `selectTruncEHModexpOf_seed_deviation` bounds.  Carries the residue-precision fit hypotheses explicitly
    (`hQfit`, per-window `hP`, no-wrap `hnw`). -/
theorem ehBranch_unmasked_readout_eq_truncCleanReadout (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (hnw : truncCleanReadout P numP g N M bits t (x + d * y) + 1 ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            (x + 2 ^ (ℓ + m) * y) 0))
      = truncCleanReadout P numP g N M bits t (x + d * y) := by
  have h := selectTruncEHModexpOf_seed_readout P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t
      hnumP hw hbits haccBits h2t hQfit x y hx hy hP 1 0 (by omega) hnw
  simpa using h

/-- **The mask-subtraction identity (`readout(s) − s = truncCleanReadout`).**  For the branch's ACTUAL mask
    seed `s` (under `s < W` and no-wrap), subtracting the known mask from the masked oracle readout recovers
    the mask-free value `truncCleanReadout … (x + d·y)` — i.e. `EHUnmaskedDeviantBranch`'s seed-`0` readout
    equals `readout(s) − s`.  Makes explicit WHY the mask must be subtracted (the reviewer's `readoutMinusSeed`
    form): the raw masked readout `s + truncCleanReadout` is NOT the deviation quantity. -/
theorem ehBranch_masked_readout_sub_seed_eq_truncCleanReadout (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits)
    (x y : ℕ) (hx : x < 2 ^ (ℓ + m)) (hy : y < 2 ^ ℓ)
    (hP : ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf (x + d * y) j k < P j ∧
        residueConst g N (P j) (x + d * y) k * ainvssOf (x + d * y) j k % (P j) = 1)
    (W s : ℕ) (hs : s < W)
    (hnw : truncCleanReadout P numP g N M bits t (x + d * y) + W ≤ N / 2 ^ t) :
    gidney_target_val (accBits + 1)
        (Gate.applyNat
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            (x + 2 ^ (ℓ + m) * y) s)) - s
      = truncCleanReadout P numP g N M bits t (x + d * y) := by
  rw [selectTruncEHModexpOf_seed_readout P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t
      hnumP hw hbits haccBits h2t hQfit x y hx hy hP W s hs hnw]
  omega

/-! ## §5. The NARROWED reduction of `WeldedGidneyAssumption2Plus.degradation`. -/

/-- **★★ NARROWED DEGRADATION REDUCTION (generic `dev`).**  From the additive split, the empirical masking
    obligation `WeldedGidneyAssumption2Plus.degradation` follows from exactly TWO explicit, concrete premises
    about the split sub-masses: the nondeviant-mass floor and the residue-sign premise.  This does NOT
    discharge the obligation — it strictly NARROWS it (the still-open EH-Lemma-1/2 Gauss-sum + masking
    content is now localized to `hnondev`, on the NONDEVIANT sub-mass alone). -/
theorem weldedGidneyAssumption2Plus_degradation_of_split (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (dev : EHBranch (ℓ + m) ℓ → Prop) [DecidablePred dev]
    (W : ℕ) (c : ℤ) (pDeviant : ℝ)
    (hnondev : (1 - pDeviant) * ehPlusLemma7Expr ℓ m d c
      ≤ ehWeldedNondeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev
          (ehUniformAmp ℓ m) W)
    (hres : 0 ≤ ehWeldedDeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev
          (ehUniformAmp ℓ m) W
        + ehWeldedCrossGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev
          (ehUniformAmp ℓ m) W) :
    (1 - pDeviant) * ehPlusLemma7Expr ℓ m d c
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W := by
  rw [ehWeldedGoodPairProbPlus_deviant_split P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      hnumP hw hbits haccBits h2t hℓ dev (ehUniformAmp ℓ m) W]
  linarith [hnondev, hres]

/-- **★★★ NARROWED GIDNEY ASSUMPTION 2 (PLUS) — packaged over the corrected UNMASKED predicate.**
    Instantiating `dev := EHUnmaskedDeviantBranch` (the mask-free, seed-independent, non-circular deviation
    predicate — fixing the earlier mask-shift bug), the full operational contract `WeldedGidneyAssumption2Plus`
    is constructed from `0 ≤ pDeviant ≤ 1` plus the two concrete split premises.  The masking content that
    remains empirical is now EXACTLY: (i) `hnondev` — the nondeviant sub-mass achieves the `(1−pDeviant)`
    ideal floor (this is where the open EH-Lemma-1/2 Gauss-sum collapse + masking-value→probability step
    live), and (ii) `hres` — the deviant+cross residue is nonnegative (its Cauchy–Schwarz floor
    `≥ −ehWeldedCrossPenalty` is proven in `ehWeldedCrossPenalty_add_deviant_cross_nonneg`, but `≥ 0` itself
    is the honest remaining stability obligation).  NOTHING else is assumed. -/
theorem weldedGidneyAssumption2Plus_of_unmasked_split (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓ : 0 < ℓ) (W : ℕ) (c : ℤ) (pDeviant : ℝ)
    (hpD0 : 0 ≤ pDeviant) (hpD1 : pDeviant ≤ 1)
    (hnondev : (1 - pDeviant) * ehPlusLemma7Expr ℓ m d c
      ≤ ehWeldedNondeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (EHUnmaskedDeviantBranch P ainvssOf numP w bits numWin g N ℓ m d M accBits t)
          (ehUniformAmp ℓ m) W)
    (hres : 0 ≤ ehWeldedDeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (EHUnmaskedDeviantBranch P ainvssOf numP w bits numWin g N ℓ m d M accBits t)
          (ehUniformAmp ℓ m) W
        + ehWeldedCrossGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (EHUnmaskedDeviantBranch P ainvssOf numP w bits numWin g N ℓ m d M accBits t)
          (ehUniformAmp ℓ m) W) :
    WeldedGidneyAssumption2Plus P ainvssOf numP w bits numWin g N ℓ m d M accBits t W c pDeviant :=
  { pDev_nonneg := hpD0
    pDev_le_one := hpD1
    degradation := weldedGidneyAssumption2Plus_degradation_of_split P ainvssOf numP w bits numWin g N ℓ m d
      M accBits t hnumP hw hbits haccBits h2t hℓ
      (EHUnmaskedDeviantBranch P ainvssOf numP w bits numWin g N ℓ m d M accBits t) W c pDeviant
      hnondev hres }

/-! ## §6. The interference cross penalty and its Cauchy–Schwarz floor (documentation infra). -/

/-- **Cross-interference penalty (magnitude, per good fibre summed).**  Twice the summed products of the
    nondeviant/deviant coherent sub-sum MAGNITUDES over good fibres.  ⚠ This is a MAGNITUDE CONTROL, NOT a
    deductible slack: `ehWeldedNondeviantGoodMass` is a SUB-component of `ehWeldedGoodPairProbPlus`, so it is
    NOT sound to conclude degradation from `(1−pDeviant)·ideal ≤ nondevMass − crossPenalty` (subtracting the
    penalty RAISES the obligation).  It is used ONLY in the Cauchy–Schwarz floor below and is NOT wired into
    the degradation contract. -/
noncomputable def ehWeldedCrossPenalty (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (dev : EHBranch (ℓ + m) ℓ → Prop)
    [DecidablePred dev] (amp : ℕ → ℂ) (W : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
    if EHGoodPairPlus ℓ m d j.val k.val then
      ∑ i : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)),
        if rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP) (ℓ + m) i.val = j.val
            ∧ rawExpVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (gidney25Dim accBits w bits numWin numP + (ℓ + m)) ℓ i.val = k.val then
          2 * ‖(∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
              (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val
                ∧ ¬ dev a),
            ehBranchCoeff (ℓ + m) ℓ amp W a)‖
            * ‖∑ a ∈ (ehBranchSet (ℓ + m) ℓ W).filter
              (fun a => ehBranchIdx P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t a = i.val
                ∧ dev a),
            ehBranchCoeff (ℓ + m) ℓ amp W a‖
        else 0
    else 0

/-- **★ SOUND cross-term floor (Cauchy–Schwarz).**  For ANY decidable `dev`, the deviant + cross residue is
    bounded below by the negated interference penalty: `0 ≤ ehWeldedCrossPenalty + ehWeldedDeviantGoodMass +
    ehWeldedCrossGoodMass`.  Fibre-by-fibre `normSq_perturbation_nonneg` (`n := ∑nondev`, `d := ∑dev`).  This
    is the CORRECT-direction quantitative handle on `hres`: it proves `deviantMass + crossMass ≥
    −ehWeldedCrossPenalty`, so the honest gap between what is proven and the `hres : 0 ≤ deviantMass +
    crossMass` premise is EXACTLY `ehWeldedCrossPenalty` (the interference magnitude, which the masking
    analysis must show is absorbed).  It does NOT discharge `hres`. -/
theorem ehWeldedCrossPenalty_add_deviant_cross_nonneg (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (dev : EHBranch (ℓ + m) ℓ → Prop)
    [DecidablePred dev] (amp : ℕ → ℂ) (W : ℕ) :
    0 ≤ ehWeldedCrossPenalty P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev amp W
      + ehWeldedDeviantGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev amp W
      + ehWeldedCrossGoodMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t dev amp W := by
  unfold ehWeldedCrossPenalty ehWeldedDeviantGoodMass ehWeldedCrossGoodMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg; intro j _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg; intro k _
  split_ifs with hgood
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg; intro i _
    split_ifs with hfib
    · exact normSq_perturbation_nonneg _ _
    · simp
  · simp

#verify_clean normSq_coherentSum_dev_split
#verify_clean normSq_perturbation_nonneg
#verify_clean ehWeldedGoodPairProbPlus_deviant_split
#verify_clean ehBranch_unmasked_readout_eq_truncCleanReadout
#verify_clean ehBranch_masked_readout_sub_seed_eq_truncCleanReadout
#verify_clean weldedGidneyAssumption2Plus_degradation_of_split
#verify_clean weldedGidneyAssumption2Plus_of_unmasked_split
#verify_clean ehWeldedCrossPenalty_add_deviant_cross_nonneg

end FormalRV.CFS
