/-
  FormalRV.Shor.CFS.EHWeldedDirectPlusCapstone — the END-TO-END welded direct-plus semantic-success capstone.

  Bundles the empirical Gidney-2025 Assumption 2 (main.tex ~789–814) into ONE named, paper-aligned structure
  `WeldedDirectPlusMaskingA2` whose degradation field is stated DIRECTLY on the concrete syntactic objects —
  the DIRECT-PLUS group ideal Born `ehGroupPlusGoodPairProbBornAll` (the ACTUAL group oracle `ehCfsTarget`) and
  the ACTUAL welded marginal `ehWeldedGoodPairProbPlus` (the Born marginal of `uc_eval ehPeriodFindingCircuitBR`).
  Then the capstone `ehWeldedDirectPlusSemanticSuccess_under_A2` composes:
    (i)   the PROVEN `≥ 1/8` group-target Born floor (`ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap`,
          plus no-wrap reindex);
    (ii)  Leg A (state-overlap deficit on the ACTUAL welded circuit) — made LOAD-BEARING in the `_legAWelded`
          variant by discharging `deficit_le` with the proven `ehWeldedLinearDeficit_canonical`;
    (iii) the named Assumption 2 structure;
    (iv)  the SAME syntactic welded object `ehWeldedGoodPairProbPlus`.

  ⚠ HONEST SCOPE.  This is NOT an UNCONDITIONAL end-to-end theorem.  The `degradation` field (state-fidelity ⇒
  good-outcome probability, on the `uc_eval` marginal) is Gidney's EMPIRICAL Assumption 2 — there is no CFS
  lemma bridging the `maskedIdeal`-state overlap deficit to the Born-marginal event degradation, and building
  one is precisely the paper's heuristic step.  So the capstone stays CONDITIONAL on the named A2 structure,
  which is the legitimate paper-assumption boundary.  The genuine advances over the raw-`hdeg` predecessor:
  (a) the four scattered empirical premises become ONE auditable assumption whose `degradation` field literally
  mentions the actual welded event; (b) Leg A is made load-bearing on `deficit_le` (the `ε/S` trade is now a
  THEOREM on the actual circuit's overlap deficit, not a free real).  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Shor.CFS.EHWeldedStateOverlap
import FormalRV.Shor.CFS.EHWeldedGoodPair
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators
open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS.EHDirectPlusNoWrapReindex
  (ehGroupPlusGoodPairProbBornAll ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap
   ehWeldedEHConditionalSuccess_directPlusGroupLegB)

/-! ## §1. The named, paper-aligned direct-plus Assumption 2. -/

/-- **Direct-plus group-target Assumption 2 (Gidney 2025, main.tex ~789–814), welded form.**  Bundles the
    empirical/heuristic paper facts against the CONCRETE syntactic objects: the DIRECT-PLUS group-target ideal
    Born `ehGroupPlusGoodPairProbBornAll` (the ACTUAL group oracle) and the ACTUAL welded marginal
    `ehWeldedGoodPairProbPlus`.  `deficit`/`εS` are the Leg-A state-overlap infidelity slots (discharged by the
    proven `ehWeldedLinearDeficit_canonical` in the `_legAWelded` variant). -/
structure WeldedDirectPlusMaskingA2
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin M accBits t : ℕ) (W : ℕ)
    (ℓ m d g h N : ℕ)
    (pDeviant Sprop deficit εS : ℝ) : Prop where
  /-- (Leg-A slot) the carried state-overlap deficit is `≤` the traded `ε/S` (a THEOREM in `_legAWelded`). -/
  deficit_le : deficit ≤ εS
  /-- `p_deviant` is a probability (sanity; paper-faithful, not used by the proof). -/
  pDeviant_nonneg : 0 ≤ pDeviant
  /-- (Assumption 2 leakage coupling, main.tex 799–800) `p_deviant ≤ S + deficit`. -/
  masking_couple : WeldedMaskingA2 pDeviant Sprop deficit
  /-- normalisation side-conditions on the mask proportion / traded infidelity. -/
  Sprop_nonneg : 0 ≤ Sprop
  εS_nonneg : 0 ≤ εS
  sum_le_one : Sprop + εS ≤ 1
  /-- (Assumption 2 DEGRADATION, main.tex 504/814) the empirical fidelity ⇒ probability step, DIRECTLY on the
      concrete objects: the ideal group Born degrades into the ACTUAL welded marginal. -/
  degradation :
    (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W

/-! ## §2. The main capstone (P3) — conditional on the named A2, on the actual welded event. -/

/-- **★★★ WELDED DIRECT-PLUS SEMANTIC SUCCESS, under the named Assumption 2 (`_under_A2`).**  On the ACTUAL
    welded marginal `ehWeldedGoodPairProbPlus` (Born marginal of `uc_eval ehPeriodFindingCircuitBR`), the good
    outcome is observed with probability `≥ (1 − (Sprop + εS))·(1/8)`, composing: the PROVEN `≥ 1/8`
    group-target Born floor (via `ehWeldedEHConditionalSuccess_directPlusGroupLegB` → the no-wrap reindex), Leg
    A, and the NAMED `WeldedDirectPlusMaskingA2`.  NO free `ℝ` ideal probability, NO `EHPlusMinusConventionBridge`,
    NO sibling minus.  ⚠ CONDITIONAL on the named A2 structure (the legitimate paper-assumption boundary). -/
theorem ehWeldedDirectPlusSemanticSuccess_under_A2
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin M accBits t : ℕ) (W : ℕ)
    (ℓ m d g h N r : ℕ) (pDeviant Sprop deficit εS : ℝ)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbits : N ≤ 2 ^ bits)
    (hnw : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m)
    (hA2 : WeldedDirectPlusMaskingA2 P ainvssOf numP w bits numWin M accBits t W ℓ m d g h N
             pDeviant Sprop deficit εS) :
    (1 - (Sprop + εS)) * (1 / 8 : ℝ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W :=
  ehWeldedEHConditionalSuccess_directPlusGroupLegB
    P ainvssOf numP w numWin M accBits t W ℓ m d g h N bits r pDeviant Sprop deficit εS
    h_pow h_period hr h_min hN hbits hnw hℓ hm hd0 hdlt
    hA2.deficit_le hA2.masking_couple hA2.degradation hA2.Sprop_nonneg hA2.εS_nonneg hA2.sum_le_one

/-! ## §3. Leg A made LOAD-BEARING (P2) — `deficit_le` DISCHARGED by `ehWeldedLinearDeficit_canonical`. -/

/-- The canonical Leg-A state-overlap deficit on the ACTUAL welded readouts — the LHS of
    `ehWeldedLinearDeficit_canonical` (overlap of the ideal `ehCfsTarget` window state against the ACTUAL
    `gidney_target_val ∘ Gate.applyNat (selectTruncEHModexpOf …)` readout window state). -/
noncomputable def ehWeldedCanonicalDeficit (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t W : ℕ) : ℝ :=
  1 - (ehGlobalOverlapGen N (2 ^ (ℓ + m) * 2 ^ ℓ)
        (fun e => EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (fun e => gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) W).re
      / ((2 ^ (ℓ + m) * 2 ^ ℓ : ℕ) : ℝ)

/-- **★★★ WELDED DIRECT-PLUS SEMANTIC SUCCESS, Leg-A LOAD-BEARING (`_legAWelded`).**  The `_under_A2` capstone
    with the `deficit`/`εS` slots INSTANTIATED to the actual Leg-A quantities: `deficit :=
    ehWeldedCanonicalDeficit …` (the overlap deficit on the ACTUAL welded circuit readouts) and `εS := ε/S`,
    and the `deficit ≤ εS` obligation DISCHARGED internally by the proven `ehWeldedLinearDeficit_canonical`
    (grounded, via `ehWeldedGateOffset_le` ← `selectTruncEHModexpOf_seed_deviation_global`, in the REAL gate
    deviation).  So the `ε/S` trade is a THEOREM on the actual circuit, not a free real.  Only the Assumption-2
    masking coupling + degradation remain assumed.  ⚠ Still CONDITIONAL on the empirical degradation (`hdeg`);
    that fidelity ⇒ event-probability step is Gidney's Assumption 2 and is NOT discharged here. -/
theorem ehWeldedDirectPlusSemanticSuccess_legAWelded
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m dbits d M accBits t : ℕ) (W S eps r : ℕ)
    (pDeviant Sprop : ℝ)
    -- Leg-A (state-overlap deficit) premises, on the ACTUAL welded circuit:
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hMge : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (hd : d < 2 ^ dbits) (hnx : ℓ + m < M) (hdny : dbits + ℓ < M) (hS : 0 < S) (hmask : S * N ≤ W)
    (hP : ∀ e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ), ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k < P j ∧
        residueConst g N (P j) ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) k
          * ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k % (P j) = 1)
    (heps : (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t ≤ N * eps)
    (hfitI : ∀ e, EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2 + W ≤ N)
    (hfitA : ∀ e, gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t + W ≤ N)
    (hdistW : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) ≤ W)
    (hnwDev : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t)
      ≤ modDev N (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t))
    -- group-floor (component i) premises:
    (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r) (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (hbitsN : N ≤ 2 ^ bits) (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m)
    -- residual Assumption-2 (masking coupling on the actual circuit deficit + degradation):
    (hmc : WeldedMaskingA2 pDeviant Sprop
             (ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W))
    (hdeg : (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
    (hSprop : 0 ≤ Sprop) (hsum_le : Sprop + (eps : ℝ) / S ≤ 1) :
    (1 - (Sprop + (eps : ℝ) / S)) * (1 / 8 : ℝ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hDeficit :
      ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W ≤ (eps : ℝ) / S := by
    unfold ehWeldedCanonicalDeficit
    exact ehWeldedLinearDeficit_canonical P ainvssOf numP w bits numWin g h N ℓ m dbits d M accBits t W S eps
      hnumP hw hbits haccBits h2t hQfit hNge hMge hco hL h_pow hd hnx hdny hS hmask hP heps hfitI hfitA
      hdistW hnwDev
  have hNpos : 0 < N := by omega
  exact ehWeldedEHConditionalSuccess_directPlusGroupLegB
    P ainvssOf numP w numWin M accBits t W ℓ m d g h N bits r pDeviant Sprop
    (ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W) ((eps : ℝ) / S)
    h_pow h_period hr h_min hNpos hbitsN hnwR hℓ hm hd0 hdlt
    hDeficit hmc hdeg hSprop (by positivity) hsum_le

/-! ## §4. Leg A as a standalone THEOREM, and the NARROWEST residual assumption (P5). -/

/-- **★ Leg A DISCHARGES the canonical deficit bound `≤ ε/S` on the ACTUAL welded circuit** — the proven
    `ehWeldedLinearDeficit_canonical` packaged through the `ehWeldedCanonicalDeficit` abbreviation.  This is
    the honest content Leg A delivers: the `ε/S` state-overlap trade is a THEOREM (grounded in the real gate
    deviation `selectTruncEHModexpOf_seed_deviation_global`), not an assumption. -/
theorem ehWeldedCanonicalDeficit_le_of_legA
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m dbits d M accBits t : ℕ) (W S eps : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hMge : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (hd : d < 2 ^ dbits) (hnx : ℓ + m < M) (hdny : dbits + ℓ < M) (hS : 0 < S) (hmask : S * N ≤ W)
    (hP : ∀ e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ), ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k < P j ∧
        residueConst g N (P j) ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) k
          * ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k % (P j) = 1)
    (heps : (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t ≤ N * eps)
    (hfitI : ∀ e, EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2 + W ≤ N)
    (hfitA : ∀ e, gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t + W ≤ N)
    (hdistW : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) ≤ W)
    (hnwDev : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t)
      ≤ modDev N (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t)) :
    ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W ≤ (eps : ℝ) / S := by
  unfold ehWeldedCanonicalDeficit
  exact ehWeldedLinearDeficit_canonical P ainvssOf numP w bits numWin g h N ℓ m dbits d M accBits t W S eps
    hnumP hw hbits haccBits h2t hQfit hNge hMge hco hL h_pow hd hnx hdny hS hmask hP heps hfitI hfitA
    hdistW hnwDev

/-- **★ The NARROWEST residual Assumption 2 (P5).**  Gidney's Assumption 2 boxed to its irreducible content:
    `pDeviant` is PINNED to the PROVEN Leg-A overlap deficit (`pDeviant_eq_legA`, a THEOREM by
    `ehWeldedCanonicalDeficit_le_of_legA`), so the ONLY assumed field is `transfer` — the fidelity ⇒
    event-probability step.  That step is genuinely paper-assumed here: the ideal group-oracle event
    (`ehGroupPlusGoodPairProbBornAll`, on `Fin(2^(ℓ+m+ℓ+bits))`) and the actual welded event
    (`ehWeldedGoodPairProbPlus`, on the larger `Fin(2^selectModexpDim…)` with modexp ancillas + mask) live on
    DISJOINT Hilbert spaces, so the generic `EventStability.eventProb_stable` (which needs ONE common `Fin D`)
    cannot be instantiated — the missing bridge is a coherent modexp-uncomputation isometry
    `Fin(2^Di) ↪ Fin(2^Dw)`, a separate large deliverable, NOT a Cauchy–Schwarz step. -/
structure EHDegradationA2
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin M accBits t : ℕ) (W : ℕ)
    (ℓ m d g h N : ℕ) (pDeviant : ℝ) : Prop where
  /-- `p_deviant` IS the PROVEN Leg-A overlap deficit on the actual welded circuit (not a free real). -/
  pDeviant_eq_legA :
    pDeviant = ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W
  /-- The SINGLE genuinely-empirical step (Gidney Assumption 2, main.tex 504/814): window-fidelity ⇒ event
      floor.  NOT Lean-derivable (disjoint Hilbert spaces; see the docstring). -/
  transfer : (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W

/-- **★★★ WELDED DIRECT-PLUS SEMANTIC SUCCESS, NARROWEST assumption (`_transferOnly`).**  Reaches the ACTUAL
    welded event `ehWeldedGoodPairProbPlus` with `(1 − ε/S)·(1/8)`, where `pDeviant` is PROVEN equal to the
    Leg-A deficit (`≤ ε/S`) — so the ONLY empirical assumption is `EHDegradationA2.transfer`.  Composes the
    proven `≥ 1/8` group floor, the proven Leg-A deficit bound, and the single narrowed Assumption-2 field. -/
theorem ehWeldedDirectPlusSemanticSuccess_transferOnly
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m dbits d M accBits t : ℕ) (W S eps r : ℕ) (pDeviant : ℝ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hMge : 1 ≤ M)
    (hco : ∀ i j : Fin numP, i ≠ j → Nat.Coprime (P i.val) (P j.val))
    (hL : N ^ M ≤ ∏ i : Fin numP, P i.val) (h_pow : h ≡ g ^ d [MOD N])
    (hd : d < 2 ^ dbits) (hnx : ℓ + m < M) (hdny : dbits + ℓ < M) (hS : 0 < S) (hmask : S * N ≤ W)
    (hP : ∀ e : Fin (2 ^ (ℓ + m) * 2 ^ ℓ), ∀ j, j < numP → 1 < P j ∧ 2 * P j ≤ 2 ^ bits ∧
      ∀ k, k < M → ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k < P j ∧
        residueConst g N (P j) ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) k
          * ainvssOf ((ehCanonicalXY ℓ m e).1 + d * (ehCanonicalXY ℓ m e).2) j k % (P j) = 1)
    (heps : (numP * bits) * modDev N (∏ i : Fin numP, P i.val) 0 + (numP * bits) * 2 ^ t ≤ N * eps)
    (hfitI : ∀ e, EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2 + W ≤ N)
    (hfitA : ∀ e, gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t + W ≤ N)
    (hdistW : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) ≤ W)
    (hnwDev : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t)
      ≤ modDev N (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t))
    (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r) (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N]))
    (hbitsN : N ≤ 2 ^ bits) (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d)
    (hdlt : d < 2 ^ m)
    (hA2 : EHDegradationA2 P ainvssOf numP w bits numWin M accBits t W ℓ m d g h N pDeviant)
    (hεS1 : (eps : ℝ) / S ≤ 1) :
    (1 - (eps : ℝ) / S) * (1 / 8 : ℝ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hDeficit := ehWeldedCanonicalDeficit_le_of_legA P ainvssOf numP w bits numWin g h N ℓ m dbits d M
    accBits t W S eps hnumP hw hbits haccBits h2t hQfit hNge hMge hco hL h_pow hd hnx hdny hS hmask hP heps
    hfitI hfitA hdistW hnwDev
  have hpd_le : pDeviant ≤ (eps : ℝ) / S := hA2.pDeviant_eq_legA ▸ hDeficit
  have h1md : (0 : ℝ) ≤ 1 - pDeviant := by linarith
  have hNpos : 0 < N := by omega
  have hfloor : (1 / 8 : ℝ) ≤ ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
    ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap ℓ m d g h N bits r h_pow h_period hr h_min hNpos
      hbitsN hnwR hℓ hm hd0 hdlt
  calc (1 - (eps : ℝ) / S) * (1 / 8 : ℝ)
      ≤ (1 - pDeviant) * (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    _ ≤ (1 - pDeviant) * ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
        mul_le_mul_of_nonneg_left hfloor h1md
    _ ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W :=
        hA2.transfer

/-! ## §5. Probability sanity (P7): the canonical deficit is a genuine `[0, ·]` quantity. -/

/-- **Generic global-deficit nonnegativity.**  `1 − Re(ehGlobalOverlapGen …)/M ≥ 0`, since each per-branch
    window fidelity `(W − dist_e)/W ∈ [0,1]` (`ehGlobalOverlapGen_re_eq`), so the `M`-average is `≤ 1`. -/
theorem ehGlobalLinearDeficit_nonneg (D M : ℕ) (base actualBase : Fin M → ℕ) (W : ℕ) (hW : 0 < W)
    (hM : 0 < M) (hfa : ∀ e, base e + W ≤ D) (hfb : ∀ e, actualBase e + W ≤ D)
    (hdist : ∀ e, Nat.dist (base e) (actualBase e) ≤ W) :
    0 ≤ 1 - (ehGlobalOverlapGen D M base actualBase W).re / M := by
  rw [ehGlobalOverlapGen_re_eq D M base actualBase W hW hfa hfb hdist]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  rw [sub_nonneg, div_le_one hMr]
  calc ∑ e : Fin M, ((W - Nat.dist (base e) (actualBase e) : ℕ) : ℝ) / W
      ≤ ∑ _e : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum (fun e _ => by
          rw [div_le_one hWr]; exact_mod_cast Nat.sub_le W (Nat.dist (base e) (actualBase e)))
    _ = (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **★ `0 ≤ ehWeldedCanonicalDeficit` (P7 — probability sanity for the pinned `pDeviant`).**  The Leg-A
    overlap deficit on the actual welded circuit is a genuine `[0, ε/S]` probability quantity. -/
theorem ehWeldedCanonicalDeficit_nonneg
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W : ℕ) (hW : 0 < W)
    (hfitI : ∀ e, EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2 + W ≤ N)
    (hfitA : ∀ e, gidney_target_val (accBits + 1)
        (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
            ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t + W ≤ N)
    (hdistW : ∀ e, Nat.dist (EHCfsTarget.ehCfsTarget g h N (ehCanonicalXY ℓ m e).1 (ehCanonicalXY ℓ m e).2)
        (gidney_target_val (accBits + 1)
          (Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
            (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
              ((ehCanonicalXY ℓ m e).1 + 2 ^ (ℓ + m) * (ehCanonicalXY ℓ m e).2) 0)) * 2 ^ t) ≤ W) :
    0 ≤ ehWeldedCanonicalDeficit P ainvssOf numP w bits numWin g h N ℓ m d M accBits t W := by
  unfold ehWeldedCanonicalDeficit
  exact ehGlobalLinearDeficit_nonneg N (2 ^ (ℓ + m) * 2 ^ ℓ) _ _ W hW (by positivity) hfitI hfitA hdistW

#verify_clean ehWeldedDirectPlusSemanticSuccess_under_A2
#verify_clean ehWeldedDirectPlusSemanticSuccess_legAWelded
#verify_clean ehWeldedCanonicalDeficit_le_of_legA
#verify_clean ehWeldedDirectPlusSemanticSuccess_transferOnly
#verify_clean ehGlobalLinearDeficit_nonneg
#verify_clean ehWeldedCanonicalDeficit_nonneg

end FormalRV.CFS
