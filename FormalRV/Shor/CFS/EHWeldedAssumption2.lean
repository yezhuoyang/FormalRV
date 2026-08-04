/-
  FormalRV.Shor.CFS.EHWeldedAssumption2 — the CANONICAL paper-faithful conditional semantic capstone.

  After the Step-2 fork (cont. 72, `gidney25_step2_fork_demo.py`): the quotient target closes Leg A
  (`ehWeldedLinearDeficit_canonical_quotient`) but breaks Leg B (non-injectivity); the exact target preserves
  Leg B but gives no masked-window Leg A (the actual mask is at the Q-scale, so the full-width overlap is
  strided/tiny).  So the exact-vs-truncated good-event transfer is NOT a masked-window object — it is Gidney's
  analytical Assumption 2 (masked measurement stability).

  This file makes that ONE residual assumption CANONICAL and honest:
    • `Gidney25WeldedAssumption2EH` — a `Prop` structure with ONE field (`transfer`); NO free real probability,
      NO free ideal state.  Its RHS is literally the actual welded good-pair probability on the exact syntactic
      circuit `ehPeriodFindingCircuitBR` / oracle `selectTruncEHModexpOf`; its LHS is the PROVEN direct-plus group
      ideal floor degraded by the paper's `2√(2·ε/S)` deviation, `ε/S` the proved quotient masked-window Leg-A
      deficit (with the `+1` rounding slack).
    • `gidney25_A2_transfer_of_overlap` — shows the transfer's honest content: it is exactly what an
      overlap-form ideal (`hφnorm`, `hIdealEq`, `hov`) yields, LOAD-BEARING composing the PROVEN actual-side event
      equality + normalization + `eventProb_stable_of_overlap`.  (What is unprovable is the existence of such an
      ideal close to the actual — the fork.)
    • `gidney25_welded_EH_semantic_success_under_Assumption2` — the canonical conditional capstone: the PROVEN
      `≥1/8` group floor + `transfer` ⇒ the actual welded good-pair lower bound.
    • `gidney25_A2_epsilon_grounded_in_quotient_legA` — grounds the assumption's `ε/S` in the proved quotient Leg A.

  ⚠ This is CONDITIONAL on `Gidney25WeldedAssumption2EH` (the paper's Assumption 2), documented as such.  It is NOT
  unconditional semantic closure, and it does NOT license resource counting.  No `sorry`/`admit`/`axiom`/`native_decide`.
-/
import FormalRV.Shor.CFS.EHCommonHilbertBridge
import FormalRV.Shor.CFS.EHQuotientLegA
import FormalRV.Shor.CFS.EHGroupFibreTotal
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators
open FormalRV.CFS.EHDirectPlusNoWrapReindex
  (ehGroupPlusGoodPairProbBornAll ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap)

/-- **★ The transfer FROM an overlap-form ideal — the honest content of Assumption 2.**  Given an ideal state
    `φ` on the REAL welded Hilbert space that (i) is normalized, (ii) has good-pair event probability equal to the
    proven direct-plus group ideal floor (`hIdealEq`), and (iii) has masked-window overlap deficit `≤ δ` with the
    actual welded state (`hov`), the actual welded good-pair probability is at least the group floor degraded by
    `2√(2δ)`.  LOAD-BEARING composition of the PROVEN actual-side event equality
    (`ehWeldedGoodPairProbPlus_eq_eventProb`) + normalization (`ehWeldedActualState_normSq_eq_one`) +
    `EventStability.eventProb_stable_of_overlap` (Cauchy–Schwarz).  The Step-2 fork shows no such `φ` is
    constructible from the truncated readout — hence this is packaged as the assumed `transfer` below. -/
theorem gidney25_A2_transfer_of_overlap
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W : ℕ)
    (φ : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)) → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓm : 0 < ℓ + m) (hℓpos : 0 < ℓ) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1))
    (hφnorm : ∑ i, Complex.normSq (φ i) = 1)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i)
        * ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0).re
      ≤ δ)
    (hIdealEq : EventStability.eventProb (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d) φ
      = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits) :
    ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits - 2 * Real.sqrt (2 * δ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hψnorm := ehWeldedActualState_normSq_eq_one P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
    hnumP hw hbits haccBits h2t hℓm hℓpos hW hWfit
  have hActualEq := ehWeldedGoodPairProbPlus_eq_eventProb P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    (ehUniformAmp ℓ m) W
  have hstab := EventStability.eventProb_stable_of_overlap
    (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d) φ
    (fun i => ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0)
    δ hδ hφnorm hψnorm hov
  rw [hIdealEq] at hstab
  rw [hActualEq]
  exact hstab

/-- **★★★ CANONICAL named paper-Assumption-2 transfer (masked measurement stability), on the ACTUAL welded objects.**
    ONE field, no free real probability, no free state.  `transfer`'s RHS is literally the actual welded good-pair
    probability on the exact syntactic circuit; its LHS is the PROVEN direct-plus group ideal floor
    `ehGroupPlusGoodPairProbBornAll` degraded by the paper's `2√(2·ε/S)` deviation (`pDeviant ≤ S + ε/S ≤ 2√ε`,
    l.789–814).  `ε/S` is the proved quotient masked-window Leg-A deficit (`ehWeldedLinearDeficit_canonical_quotient`,
    incl. the `+1` rounding slack — see `gidney25_A2_epsilon_grounded_in_quotient_legA`).  This is the SINGLE residual
    assumption; the Step-2 fork (cont. 72) shows it is NOT a masked-window object, so it is genuinely assumed. -/
structure Gidney25WeldedAssumption2EH
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W S eps : ℕ) : Prop where
  transfer :
    ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits - 2 * Real.sqrt (2 * ((eps : ℝ) / (S : ℝ)))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W

/-- **★★★ THE CANONICAL CONDITIONAL SEMANTIC CAPSTONE.**  Under the named paper Assumption 2
    (`Gidney25WeldedAssumption2EH`), the actual welded good-pair probability on the EXACT syntactic circuit
    `ehPeriodFindingCircuitBR` / oracle `selectTruncEHModexpOf` satisfies `1/8 − 2√(2·ε/S) ≤ …`.  Composes:
    (i) the PROVEN direct-plus group Born floor `ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap` (LOAD-BEARING —
    substitutes `1/8` for the group object in the transfer LHS); (ii) the assumed `transfer`.  The actual-side event
    equality + normalization are LOAD-BEARING inside `gidney25_A2_transfer_of_overlap` (the transfer's honest
    content).  NO free real probability, NO legacy `WeldedDirectPlusMaskingA2` wrapper, NO resource counting. -/
theorem gidney25_welded_EH_semantic_success_under_Assumption2
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W S eps r : ℕ)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hA2 : Gidney25WeldedAssumption2EH P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W S eps) :
    (1 / 8 : ℝ) - 2 * Real.sqrt (2 * ((eps : ℝ) / (S : ℝ)))
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hfloor : (1 / 8 : ℝ) ≤ ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
    ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap ℓ m d g h N bits r h_pow h_period hr h_min hN
      hbitsN hnwR hℓ hm hd0 hdlt
  have ht := hA2.transfer
  linarith

/-- **Grounding of the Assumption-2 `ε`.**  The `ε/S` deviation in `Gidney25WeldedAssumption2EH.transfer` is exactly
    the PROVED quotient masked-window Leg-A deficit magnitude — `ehWeldedLinearDeficit_canonical_quotient` at the
    circuit's native `Q = N/2^t` scale (correct mask `S·Q ≤ W`, `+1` rounding slack via
    `quotient_dist_from_Nspace_dev`).  This GROUNDS the assumed `ε` (it is a realizable masked-window deficit); it is
    NOT a bound on the actual `uc_eval` overlap — the Step-2 fork shows those differ (that gap is exactly why the
    transfer is assumed, not proved). -/
theorem gidney25_A2_epsilon_grounded_in_quotient_legA
    (N t M : ℕ) (baseQ actualQ : Fin M → ℕ) (W S eps : ℕ)
    (hW : 0 < W) (hQ : 0 < N / 2 ^ t) (hS : 0 < S) (hM : 0 < M)
    (hfa : ∀ e, baseQ e + W ≤ N / 2 ^ t) (hfb : ∀ e, actualQ e + W ≤ N / 2 ^ t)
    (hdist : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ W)
    (hdistN : ∀ e, Nat.dist (baseQ e) (actualQ e) ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W) :
    1 - (ehGlobalOverlapGen (N / 2 ^ t) M baseQ actualQ W).re / M ≤ (eps : ℝ) / S :=
  ehWeldedLinearDeficit_canonical_quotient N t M baseQ actualQ W S eps hW hQ hS hM hfa hfb hdist hdistN hmask

/-! ## §2. The PAPER-SHAPED Assumption 2 (multiplicative shot-failure) + bridge to the additive transfer. -/

/-- The proven direct-plus group ideal floor is a probability `≤ 1` (the all-pair good mass is a sub-sum of the
    total Born mass, which is `≤ 1` by `groupFibreSumPlus_total_le_one`). -/
theorem ehGroupPlusGoodPairProbBornAll_le_one (ℓ m d g h N bits : ℕ)
    (hℓm : 0 < ℓ + m) (hℓ : 0 < ℓ) (hN : 0 < N) (hbits : N ≤ 2 ^ bits) :
    ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits ≤ 1 := by
  refine le_trans ?_ (groupFibreSumPlus_total_le_one ℓ m g h N bits hℓm hℓ hN hbits)
  unfold EHDirectPlusNoWrapReindex.ehGroupPlusGoodPairProbBornAll
  refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => ?_))
  by_cases hgood : EHGoodPairPlus ℓ m d j.val k.val
  · simp only [hgood, if_true, le_refl]
  · simp only [hgood, if_false]
    exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

/-- **★★★ CONSERVATIVE (Lean-side) Assumption 2 — additive-compatible parameterization.**  The MULTIPLICATIVE
    shot-failure form with the deviation bound in the Lean-side conservative form `pDeviant ≤ 2√(2·ε/S)`, `ε/S` the
    quotient masked-window deficit.  ⚠ This is NOT the literal paper formula (`pDeviant ≤ maskProp + ε/maskProp`,
    see `Gidney25PaperAssumption2EH` below) — it is a conservative additive-compatible parameterization convenient
    for the additive bridge.  The literal paper shape + its optimization + the parameter-translation bridge are
    provided separately. -/
structure Gidney25ConservativeA2EH
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W S eps : ℕ) (pDeviant : ℝ) : Prop where
  /-- The shot-failure rate is a genuine (nonnegative) probability. -/
  hpd_nonneg : 0 ≤ pDeviant
  /-- Lean-side conservative deviation bound (dominates the paper's optimized `2√ε` — see the paper bridge). -/
  hpd_bound : pDeviant ≤ 2 * Real.sqrt (2 * ((eps : ℝ) / (S : ℝ)))
  /-- Paper l.785: mask proportion `S` ⇒ `(1−S)` chance of behaving unmasked ⇒ multiplicative degradation. -/
  degrade : (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
    ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W

/-- **★ BRIDGE: conservative (multiplicative) ⇒ additive `Gidney25WeldedAssumption2EH`.**  From
    `(1−pDeviant)·ideal ≤ actual`, `0 ≤ pDeviant ≤ 2√(2ε/S)`, and the proven `ideal ≤ 1`, derive
    `ideal − 2√(2ε/S) ≤ actual` (via `pDeviant·ideal ≤ pDeviant ≤ 2√(2ε/S)`). -/
theorem Gidney25ConservativeA2EH.to_WeldedAssumption2EH
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W S eps : ℕ) (pDeviant : ℝ)
    (hℓm : 0 < ℓ + m) (hℓ : 0 < ℓ) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hcons : Gidney25ConservativeA2EH P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W S eps pDeviant) :
    Gidney25WeldedAssumption2EH P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W S eps where
  transfer := by
    have hideal1 := ehGroupPlusGoodPairProbBornAll_le_one ℓ m d g h N bits hℓm hℓ hN hbits
    have hprod : pDeviant * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits ≤ pDeviant :=
      mul_le_of_le_one_right hcons.hpd_nonneg hideal1
    have hdeg := hcons.degrade
    have hpb := hcons.hpd_bound
    nlinarith [hprod, hdeg, hpb]

/-- **★ Paper's Assumption-2 optimization (main.tex l.808–814).**  The paper minimizes the two-error sum
    `maskProp + ε/maskProp` by choosing `maskProp = √ε`, giving exactly `2√ε`: `√ε + ε/√ε = 2√ε` for `ε ≥ 0`. -/
theorem paperDeviant_opt (ε : ℝ) (hε : 0 ≤ ε) :
    Real.sqrt ε + ε / Real.sqrt ε = 2 * Real.sqrt ε := by
  rcases eq_or_lt_of_le hε with h0 | hpos
  · rw [← h0]; simp
  · have hs : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hdiv : ε / Real.sqrt ε = Real.sqrt ε := by
      rw [div_eq_iff hs]; exact (Real.mul_self_sqrt hε).symm
    rw [hdiv]; ring

/-- **★★★ LITERAL paper Assumption 2 (Gidney main.tex l.789–814).**  The paper's OWN two-error decomposition:
    `pDeviant ≤ maskProp + ε/maskProp` (masking-sacrifice `maskProp` + infidelity `ε/maskProp`) with multiplicative
    degradation `(1−pDeviant)·ideal ≤ actual`.  `maskProp`, `ε` are the paper's real parameters (mask proportion,
    modular deviation); optimize via `paperDeviant_opt` (`maskProp=√ε ⇒ 2√ε`).  The `to_Conservative` bridge carries
    the EXPLICIT paper↔Lean parameter translation. -/
structure Gidney25PaperAssumption2EH
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W : ℕ) (pDeviant maskProp ε : ℝ) : Prop where
  /-- The shot-failure rate is a genuine (nonnegative) probability. -/
  hpd_nonneg : 0 ≤ pDeviant
  /-- Paper l.808: the LITERAL two-error sum `pDeviant ≤ maskProp + ε/maskProp`. -/
  hpd_paper : pDeviant ≤ maskProp + ε / maskProp
  /-- Paper l.785: multiplicative degradation of the ideal good-event probability. -/
  degrade : (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
    ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W

/-- **★ BRIDGE: literal paper ⇒ Lean-side conservative.**  Given the EXPLICIT parameter translation `htrans`
    (`maskProp + ε/maskProp ≤ 2√(2·epsN/SN)` — the paper's shot-failure lies within the Lean conservative bound;
    e.g. `maskProp=√ε` gives `2√ε ≤ 2√(2·epsN/SN)` whenever `ε ≤ 2·epsN/SN`), the literal paper structure yields
    `Gidney25ConservativeA2EH`.  Makes the paper↔Lean translation EXPLICIT rather than asserted. -/
theorem Gidney25PaperAssumption2EH.to_Conservative
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W SN epsN : ℕ) (pDeviant maskProp ε : ℝ)
    (hpaper : Gidney25PaperAssumption2EH P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W pDeviant maskProp ε)
    (htrans : maskProp + ε / maskProp ≤ 2 * Real.sqrt (2 * ((epsN : ℝ) / (SN : ℝ)))) :
    Gidney25ConservativeA2EH P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W SN epsN pDeviant where
  hpd_nonneg := hpaper.hpd_nonneg
  hpd_bound := le_trans hpaper.hpd_paper htrans
  degrade := hpaper.degrade

#verify_clean gidney25_A2_transfer_of_overlap
#verify_clean gidney25_welded_EH_semantic_success_under_Assumption2
#verify_clean gidney25_A2_epsilon_grounded_in_quotient_legA
#verify_clean ehGroupPlusGoodPairProbBornAll_le_one
#verify_clean Gidney25ConservativeA2EH.to_WeldedAssumption2EH
#verify_clean paperDeviant_opt
#verify_clean Gidney25PaperAssumption2EH.to_Conservative

end FormalRV.CFS

#verify_clean FormalRV.CFS.Gidney25ConservativeA2EH
#verify_clean FormalRV.CFS.Gidney25PaperAssumption2EH
