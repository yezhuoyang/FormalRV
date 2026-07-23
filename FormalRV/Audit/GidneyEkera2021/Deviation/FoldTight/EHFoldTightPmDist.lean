/-
  FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist
  ════════════════════════════════════════════════════════════════════════════
  THE √(nY+nX)-TIGHTER FOLD pmDist BOUND — abstract machinery (PROVEN) + the ONE named concrete
  obligation, reducing the fold's coset-band deviation from the COHERENT-TRIANGLE `(nY+nX)·2√(coset_ε)`
  to the gidney2019-once `2√((nY+nX)·coset_ε)`.

  ──────────────────────────────────────────────────────────────────────────────
  ★ STEP-0 VERDICT (verified FIRST-HAND, not re-derived).  The existing loose bound
  `EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le` (:138) is a COHERENT-TRIANGLE telescope:
  an induction on the pass count using `pmDist_triangle` to SUM the per-pass `pmDist`s, advancing the ideal
  by `foldIdealStateAtMul_onePass`.  That gives `(nY+nX)·2√(coset_ε)` with `coset_ε = 2·mulNumWin/2^cm`.

  The tighter route is ONE application of `pmDist_le_of_agree_off` (PmDistLocalDeviation, the pmDist analog
  of Gidney2019's `quantum_deviation_trace_distance_le`) to the FINAL fold state, with the bad set `B` = the
  UNION of the per-pass wrap supports and total mass `ε_total = bornWeightOn (fold) B`.  If
  `ε_total ≤ (nY+nX)·coset_ε` (ℓ²-subadditivity), `pmDist ≤ √(4·(nY+nX)·coset_ε) = 2√((nY+nX)·coset_ε)` — a
  factor `√(nY+nX) ≈ 25` tighter, dropping the `hdev` threshold from `cm ≥ 45` to `cm ≥ 36`, which GE2021's
  actual `cm ≈ 43.6` clears with `~7.6` bits of margin.

  ⚠️ DOES ℓ²-SUBADDITIVITY HOLD? — the decisive question, RE-ANSWERED 2026-07-14 after checking the ACTUAL
  per-pass definitions.  Feasible in principle, but TWO candidate routes were checked and the "clean" one is
  REFUTED — the genuine route is a hybrid/pushforward MILESTONE (details + which lemma to build first are in the
  `FoldTightAgreeOff — STEP-0 design verdict` block at the END of this file).  In brief:

    • ROUTE (a), input(e)-indexed `B = {e : ideal e-trajectory wraps at some pass}` with EXACT off-`B`
      agreement — **REFUTED.**  `twoCosetDataBadYAtMul` (EHMulTwoCoset:1095) `= (jointWrapBad2 …).image (…)`
      is a FIXED, control/pass-INDEPENDENT DATA-register band; the coset-band TAIL has mass `≤ coset_ε > 0`
      there for essentially EVERY `e` (the mass lemmas :1389/:1407 bound it, not zero it).  So there is no
      per-`e` wrap/no-wrap dichotomy giving exact off-`B` agreement — that would need a per-pass
      "wrap-free ⇒ exact on ALL data indices" lemma, which does NOT exist.

    • ROUTE (b), hybrid/pushforward `B = ⋃ₖ (passes_{k+1..t})(twoCosetDataBadYAtMul)` — VIABLE, and now
      substantially BUILT.  The per-pass `DataRelabelAgreeOff_R` (:1288) is stated for a pass on the IDEAL
      intermediate; the fold's later passes act on the ALREADY-WRAPPED real state, so it does not compose
      directly.  A HYBRID argument telescopes `fold_t − ideal_t = Σₖ passes_{k+1..t}·(P_k − I_k)(ideal_{k-1})`,
      each term supported on `passes_{k+1..t}(twoCosetDataBadYAtMul)` — which stays SMALL because each fold pass
      is a PERMUTATION gate (classical reversible arith, pre-QFT).  STATUS of the three pieces (2026-07-14):
        (i)  passes are permutation gates — ALREADY BUILT (my earlier "only unitary exists" was WRONG):
             `Gate.Spec.UCEvalBridge.{gateToPerm, uc_eval_basis_agree, uc_eval_eq_permState}` give
             `uc_eval(toUCom g)·s = permState (gateToPerm g …).symm s` for any WellTyped `g`; permutations
             RELOCATE support bijectively, they do not spread it.
        (ii) the hybrid telescoping (AGREE-OFF half) — BUILT here's sibling `EHFoldHybridAgreeOff`
             (`hybrid_agree_off` / `hybrid_pmDist_le`, 4 #verify_clean, gate-agnostic): `physFold`/`accBad`
             + the induction that pushes the accumulated agree-off through each pass's permutation and composes
             with the per-pass agreement.  Feeds `pmDist_le_of_agree_off` ⇒ `pmDist ≤ √(4·W)`.
        (iii) pushforward bad-set MASS — the single-gate identity is ALREADY BUILT
             (`InPlaceComposedMass.bornWeightOn_permState_symm`); the RESIDUAL is the two FINAL-state masses on
             `accBad` (the `hm1`/`hm2` of `hybrid_pmDist_le`): the relocated per-pass masses need a
             disjointness/agreement coupling because the ideal trajectory and the physical passes diverge on
             the later wrap sets.  THAT coupling is the one remaining milestone; not faked here.

  This is precisely the milestone the loose triangle AVOIDS (it sums per-pass distances via unitary-invariance
  and never forms a final-state agree-off).  REMAINING TO BUILD: the relocated per-pass MASS coupling (iii).

  ──────────────────────────────────────────────────────────────────────────────
  ★ WHAT IS PROVEN HERE (kernel-clean): the ABSTRACT half of the tight bound.
    • `bornWeightOn_union_le` / `bornWeightOn_biUnion_le` — Born-weight (ℓ²) subadditivity over a union of
      bad sets (the reusable subadditivity core).
    • `pmDist_tight_of_union_agree_off` — the gidney2019-ONCE composition: if `s₁,s₂` agree off `⋃ₖ Bₖ` and
      each per-pass mass (both states) is `≤ cε`, then `pmDist s₁ s₂ ≤ 2√((#passes)·cε)` — a SINGLE
      `pmDist_le_of_agree_off` at the union bad set, NOT a per-pass triangle.  This is the tight bound's
      analytic engine; instantiating it on the concrete fold is exactly the named `FoldTightAgreeOff`
      obligation above.

  So the tight fold bound = this PROVEN machinery + the ONE concrete `FoldTightAgreeOff` obligation.  The
  matching `hdev`-threshold arithmetic (`cm ≥ 36`, GE2021 clears) is proven in
  `EHResourceSeparatingMass` §6.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.GidneyInPlace.Deviation.Engine.PmDistLocalDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist

open scoped BigOperators
open FormalRV.SQIRPort (QState)
open FormalRV.Shor.Approx (pmDist)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.GidneyInPlace.PmDistLocalDeviation (pmDist_le_of_agree_off)

/-! ## §1. Born-weight (ℓ²) subadditivity over a union of bad sets. -/

/-- **★ Born-weight subadditivity over a binary union.**  `bornWeightOn u (A ∪ B) ≤ bornWeightOn u A +
    bornWeightOn u B` (inclusion–exclusion drops the nonneg `A ∩ B` term). -/
theorem bornWeightOn_union_le {d : Nat} (u : QState d) (A B : Finset (Fin d)) :
    bornWeightOn u (A ∪ B) ≤ bornWeightOn u A + bornWeightOn u B := by
  classical
  unfold bornWeightOn
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun i => Complex.normSq (u i 0))
  have hi : 0 ≤ ∑ i ∈ A ∩ B, Complex.normSq (u i 0) :=
    Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  linarith

/-- **★ Born-weight subadditivity over an indexed union** (the ℓ²-subadditivity the tight fold bound needs):
    `bornWeightOn u (⋃ₖ Bₖ) ≤ ∑ₖ bornWeightOn u (Bₖ)`.  Induction on the index finset via
    `bornWeightOn_union_le`. -/
theorem bornWeightOn_biUnion_le {d : Nat} {ι : Type*} [DecidableEq ι]
    (u : QState d) (idx : Finset ι) (Bs : ι → Finset (Fin d)) :
    bornWeightOn u (idx.biUnion Bs) ≤ ∑ k ∈ idx, bornWeightOn u (Bs k) := by
  classical
  induction idx using Finset.induction with
  | empty => simp [bornWeightOn]
  | @insert k s hk ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    calc bornWeightOn u (Bs k ∪ s.biUnion Bs)
        ≤ bornWeightOn u (Bs k) + bornWeightOn u (s.biUnion Bs) := bornWeightOn_union_le u _ _
      _ ≤ bornWeightOn u (Bs k) + ∑ j ∈ s, bornWeightOn u (Bs j) := by linarith [ih]

/-! ## §2. The gidney2019-ONCE tight bound (the tight bound's analytic engine, PROVEN). -/

/-- **★★ TIGHT pmDist FROM A UNION AGREE-OFF — the √(#passes) improvement.**  If `s₁, s₂` agree (amplitude
    level) OFF the union bad set `⋃_{k∈idx} Bₖ`, and each per-pass Born mass (of BOTH states) is `≤ cε`,
    then `pmDist s₁ s₂ ≤ 2√((#idx)·cε)`.  ONE application of `pmDist_le_of_agree_off` at the union bad set
    with `W = (#idx)·cε` (bounded by `bornWeightOn_biUnion_le` + per-pass `hm`), giving
    `√(4·(#idx)·cε) = 2√((#idx)·cε)` — a factor `√(#idx)` tighter than the coherent per-pass triangle
    `(#idx)·2√(cε)`.  This is the analytic engine of the tighter fold bound; instantiating it on the
    concrete fold is the named `FoldTightAgreeOff` obligation (see the header STEP-0 verdict). -/
theorem pmDist_tight_of_union_agree_off {d : Nat} {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : QState d) (idx : Finset ι) (Bs : ι → Finset (Fin d)) (cε : ℝ)
    (hagree : ∀ i, i ∉ idx.biUnion Bs → s₁ i 0 = s₂ i 0)
    (hm1 : ∀ k ∈ idx, bornWeightOn s₁ (Bs k) ≤ cε)
    (hm2 : ∀ k ∈ idx, bornWeightOn s₂ (Bs k) ≤ cε) :
    pmDist s₁ s₂ ≤ 2 * Real.sqrt (((idx.card : ℝ)) * cε) := by
  have hcard : ∀ (u : QState d) (hm : ∀ k ∈ idx, bornWeightOn u (Bs k) ≤ cε),
      bornWeightOn u (idx.biUnion Bs) ≤ (idx.card : ℝ) * cε := by
    intro u hm
    calc bornWeightOn u (idx.biUnion Bs) ≤ ∑ k ∈ idx, bornWeightOn u (Bs k) :=
          bornWeightOn_biUnion_le u idx Bs
      _ ≤ ∑ _k ∈ idx, cε := Finset.sum_le_sum hm
      _ = (idx.card : ℝ) * cε := by rw [Finset.sum_const, nsmul_eq_mul]
  have h := pmDist_le_of_agree_off s₁ s₂ (idx.biUnion Bs) ((idx.card : ℝ) * cε)
    hagree (hcard s₁ hm1) (hcard s₂ hm2)
  -- √(4·(card·cε)) = 2·√(card·cε)
  rwa [show (4 : ℝ) * ((idx.card : ℝ) * cε) = 2 ^ 2 * ((idx.card : ℝ) * cε) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist.bornWeightOn_union_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist.bornWeightOn_biUnion_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist.pmDist_tight_of_union_agree_off

end FormalRV.Audit.GidneyEkera2021.EHFoldTightPmDist
