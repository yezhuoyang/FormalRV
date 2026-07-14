/-
  FormalRV.Shor.CFS.EHCommonHilbertBridge — the COMMON-HILBERT reduction that replaces the empirical
  `EHDegradationA2.transfer` with a DERIVED additive bound, modulo a concrete embedding.

  The reviewer's key correction: the ideal event `ehGroupPlusGoodPairProbBornAll` and the actual welded event
  `ehWeldedGoodPairProbPlus` are BOTH exactly `∑_{i : dec i ∈ Good} ‖ψ i‖²` = `EventStability.eventProb`
  (`decoderMarginalProb`), differing ONLY in their Hilbert-space dimension (`bits` vs `selectModexpDim`).  So
  the last gap is NOT empirical — it is a common-Hilbert EMBEDDING/isometry task.

  This file:
  * `decoderGoodProb_eq_eventProb` (P1) — the decoder-marginal good mass IS `eventProb`, so the generic
    `EventStability.eventProb_stable` applies verbatim (no parallel probability-stability stack).
  * `ehWeldedDirectPlusSemanticSuccess_additive_of_commonHilbert` (P5/P6) — GIVEN a common-Hilbert state pair
    `ψ` (actual welded) `φ` (embedded ideal) with an `ℓ²` distance bound `η` and the two event-equalities, the
    ACTUAL welded good mass is `≥ 1/8 − 2√η`.  NO `EHDegradationA2.transfer`, NO empirical assumption — the
    `2√η` is honest Cauchy–Schwarz slack.  The residual is the two event-equalities + the distance bound: a
    GEOMETRIC/embedding obligation (constructing the ancilla-clean embedded state `φ` on the welded space),
    NOT a probabilistic-modeling assumption.

  ⚠ SCOPE: the embedded state `φ` and its event-equality `hIdealEq` (its welded-decoder two-register marginal
  equals `ehGroupPlusGoodPairProbBornAll`) are NOT yet constructed — that is the coherent modexp-uncomputation
  isometry `Fin(2^bits) ↪ Fin(2^selectModexpDim)` (infrastructure: `bandEmbed2At`, `pmDist_matrix_unitary_invariant`).
  Here they are the explicit, dischargeable hypotheses of the reduction.  No `sorry`/`admit`/`native_decide`/axioms.
-/
import FormalRV.Shor.CFS.EHEventStability
import FormalRV.Shor.CFS.EHWeldedGoodPair
import FormalRV.Shor.CFS.EHDirectPlusNoWrapReindex
import FormalRV.Shor.CFS.CoherentMaskedMeasure
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open scoped BigOperators
open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework (f_to_vec)
open FormalRV.CFS.EHDirectPlusNoWrapReindex
  (ehGroupPlusGoodPairProbBornAll ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap)

/-! ## §1. The decoder-marginal good mass IS `eventProb` (P1 — reuse `eventProb_stable`). -/

/-- **★ P1 BRIDGE.**  The decoder-marginal Born mass summed over a good target set `Good` equals the generic
    `EventStability.eventProb` of the fibre event set `{i | dec i ∈ Good}` — so the reusable
    `EventStability.eventProb_stable` (ℓ²-stability, Cauchy–Schwarz) applies verbatim.  No parallel stack. -/
theorem decoderGoodProb_eq_eventProb (dim : ℕ) (dec : ℕ → ℕ) (Good : Finset ℕ)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ y ∈ Good, decoderMarginalProb dim dec ψ y)
      = EventStability.eventProb
          (Finset.univ.filter (fun i : Fin (2 ^ dim) => dec i.val ∈ Good)) (fun i => ψ i 0) := by
  unfold decoderMarginalProb EventStability.eventProb
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : dec i.val ∈ Good
  · rw [if_pos hi, Finset.sum_eq_single (dec i.val)]
    · rw [if_pos rfl]
    · intro y _ hne; rw [if_neg (fun h => hne h.symm)]
    · intro h; exact absurd hi h
  · rw [if_neg hi]
    refine Finset.sum_eq_zero (fun y hy => ?_)
    exact if_neg (fun h => hi (by rw [h]; exact hy))

/-! ## §2. The hdeg-free ADDITIVE reduction (P5/P6). -/

/-- **★★★ HDEG-FREE ADDITIVE COMMON-HILBERT REDUCTION.**  Replaces the empirical `EHDegradationA2.transfer`
    with a DERIVED bound.  Given, on ONE common welded Hilbert space `Fin Dw`: the actual welded state `ψ`, an
    embedded ideal state `φ`, an event set `E`, an `ℓ²` distance `∑‖ψ−φ‖² ≤ η`, and the two event-equalities
    (`E`-mass of `ψ` is the welded event, `E`-mass of `φ` is the ideal group event), the ACTUAL welded good
    outcome probability is `≥ 1/8 − 2√η`.  Proof = the proven `≥ 1/8` group floor + `eventProb_stable` (the
    `2√η` is Cauchy–Schwarz slack).  NO `transfer`, NO empirical assumption; the residual is the concrete
    embedding (the `hIdealEq`/`hdist` hypotheses), a GEOMETRIC obligation. -/
theorem ehWeldedDirectPlusSemanticSuccess_additive_of_commonHilbert
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W r : ℕ)
    {Dw : ℕ} (ψ φ : Fin Dw → ℂ) (E : Finset (Fin Dw)) (η : ℝ) (hη : 0 ≤ η)
    (hψnorm : ∑ i, Complex.normSq (ψ i) ≤ 1) (hφnorm : ∑ i, Complex.normSq (φ i) ≤ 1)
    (hdist : ∑ i, Complex.normSq (ψ i - φ i) ≤ η)
    (hActualEq : EventStability.eventProb E ψ
      = ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
    (hIdealEq : EventStability.eventProb E φ = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) - 2 * Real.sqrt η
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hfloor : (1 / 8 : ℝ) ≤ ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
    ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap ℓ m d g h N bits r h_pow h_period hr h_min hN
      hbitsN hnwR hℓ hm hd0 hdlt
  have hsymm : ∑ i, Complex.normSq (φ i - ψ i) ≤ η := by
    have hcong : ∀ i, Complex.normSq (φ i - ψ i) = Complex.normSq (ψ i - φ i) := by
      intro i; rw [show φ i - ψ i = -(ψ i - φ i) by ring, Complex.normSq_neg]
    rw [Finset.sum_congr rfl (fun i _ => hcong i)]; exact hdist
  -- event stability with roles φ (ideal) → ψ (actual): eventProb E φ − 2√η ≤ eventProb E ψ
  have hstab := EventStability.eventProb_stable E φ ψ η hη hφnorm hψnorm hsymm
  rw [hIdealEq, hActualEq] at hstab
  linarith [hfloor, hstab]

/-! ## §2b. The OVERLAP-form reduction (the CORRECT masked-window mechanism). -/

/-- **★★★ HDEG-FREE ADDITIVE REDUCTION, OVERLAP FORM.**  The mechanism-correct sibling of
    `…_of_commonHilbert`: the input is the OVERLAP DEFICIT `1 − Re⟪φ,ψ⟫ ≤ δ` (Fuchs–van de Graaf), NOT an `ℓ²`
    coordinate distance.  This is the shape Leg A actually delivers (`ehWeldedLinearDeficit_canonical` bounds a
    masked-window overlap deficit), and it is the ONLY sound route: distinct computational basis states are
    orthogonal, so a per-basis / bit-count distance is useless — the closeness lives in the overlap of the
    width-`W` masked target windows (the actual welded state IS masked via its `s`-sum).  Given normalised
    `ψ` (actual) and `φ` (ideal) on a common `Fin Dw`, overlap deficit `≤ δ`, and the two event-equalities, the
    actual welded good outcome is `≥ 1/8 − 2√(2δ)`.  Proof = the proven group floor + `eventProb_stable_of_overlap`. -/
theorem ehWeldedDirectPlusSemanticSuccess_additive_of_overlap
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W r : ℕ)
    {Dw : ℕ} (ψ φ : Fin Dw → ℂ) (E : Finset (Fin Dw)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hψnorm : ∑ i, Complex.normSq (ψ i) = 1) (hφnorm : ∑ i, Complex.normSq (φ i) = 1)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i) * ψ i).re ≤ δ)
    (hActualEq : EventStability.eventProb E ψ
      = ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W)
    (hIdealEq : EventStability.eventProb E φ = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) - 2 * Real.sqrt (2 * δ)
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hfloor : (1 / 8 : ℝ) ≤ ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits :=
    ehGroupPlusGoodPairProbBornAll_ge_eighth_of_noWrap ℓ m d g h N bits r h_pow h_period hr h_min hN
      hbitsN hnwR hℓ hm hd0 hdlt
  have hstab := EventStability.eventProb_stable_of_overlap E φ ψ δ hδ hφnorm hψnorm hov
  rw [hIdealEq, hActualEq] at hstab
  linarith [hfloor, hstab]

/-! ## §3. The ACTUAL welded event as `eventProb` on the REAL welded Hilbert space (P1, discharges `hActualEq`). -/

/-- The good-pair image set on the joint decoder value line: `{ j + 2^(ℓ+m)·k | EHGoodPairPlus ℓ m d j k }`. -/
noncomputable def ehWeldedPairImage (ℓ m d : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun p : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ) => EHGoodPairPlus ℓ m d p.1.val p.2.val)).image
    (fun p => p.1.val + 2 ^ (ℓ + m) * p.2.val)

/-- The joint pair map `(j,k) ↦ j + 2^(ℓ+m)·k` is injective (little-endian pairing, `j < 2^(ℓ+m)`). -/
theorem ehWeldedPairMap_injective (ℓ m : ℕ) :
    Function.Injective (fun p : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ) => p.1.val + 2 ^ (ℓ + m) * p.2.val) := by
  rintro ⟨⟨j1, hj1⟩, ⟨k1, hk1⟩⟩ ⟨⟨j2, hj2⟩, ⟨k2, hk2⟩⟩ h
  have h' : j1 + 2 ^ (ℓ + m) * k1 = j2 + 2 ^ (ℓ + m) * k2 := h
  have hP : 0 < 2 ^ (ℓ + m) := Nat.two_pow_pos (ℓ + m)
  have e1 : (j1 + 2 ^ (ℓ + m) * k1) % 2 ^ (ℓ + m) = j1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj1]
  have e2 : (j2 + 2 ^ (ℓ + m) * k2) % 2 ^ (ℓ + m) = j2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2]
  have hjeq : j1 = j2 := by rw [← e1, ← e2, h']
  have hkeq : k1 = k2 := Nat.eq_of_mul_eq_mul_left hP (by omega)
  simp only [Prod.mk.injEq, Fin.mk.injEq]
  exact ⟨hjeq, hkeq⟩

/-- Reindex: the guarded `(j,k)` double sum of a decoder marginal collapses to a sum over the pair image. -/
theorem ehWeldedPairImage_sum (dim ℓ m d : ℕ) (dec : ℕ → ℕ) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ v ∈ ehWeldedPairImage ℓ m d, decoderMarginalProb dim dec ψ v)
      = ∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
          if EHGoodPairPlus ℓ m d j.val k.val then
            decoderMarginalProb dim dec ψ (j.val + 2 ^ (ℓ + m) * k.val) else 0 := by
  unfold ehWeldedPairImage
  rw [Finset.sum_image (fun p1 _ p2 _ h => ehWeldedPairMap_injective ℓ m h),
      Finset.sum_filter, Fintype.sum_prod_type]

/-- **★ GENERIC ACTUAL-SIDE EVENT EQUALITY.**  The welded good-pair marginal sum equals `eventProb` of the
    welded good-pair event set — for ANY state `ψ` on the welded space.  Reindex + `decoderGoodProb_eq_eventProb`. -/
theorem ehWeldedGoodPair_marginal_eq_eventProb (dim gid ℓ m d : ℕ) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ j : Fin (2 ^ (ℓ + m)), ∑ k : Fin (2 ^ ℓ),
        if EHGoodPairPlus ℓ m d j.val k.val then
          ehTwoRegMarginalProb dim gid (ℓ + m) ℓ ψ j.val k.val else 0)
      = EventStability.eventProb
          (Finset.univ.filter
            (fun i : Fin (2 ^ dim) => ehRawPairVal dim gid (ℓ + m) ℓ i.val ∈ ehWeldedPairImage ℓ m d))
          (fun i => ψ i 0) := by
  simp only [ehTwoRegMarginalProb]
  rw [← ehWeldedPairImage_sum dim ℓ m d (fun i => ehRawPairVal dim gid (ℓ + m) ℓ i) ψ]
  exact decoderGoodProb_eq_eventProb dim (fun i => ehRawPairVal dim gid (ℓ + m) ℓ i)
    (ehWeldedPairImage ℓ m d) ψ

/-- The ACTUAL welded state (the exact vector under the `ehTwoRegMarginalProb` in `ehWeldedGoodPairProbPlus`):
    `uc_eval (ehPeriodFindingCircuitBR …) · (uniform x/y/s superposition)`. -/
noncomputable def ehWeldedActualState (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) :
    Matrix (Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))) (Fin 1) ℂ :=
  uc_eval (ehPeriodFindingCircuitBR P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M accBits t)
    * (∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ), ∑ s ∈ Finset.range W,
        (amp (x.val + 2 ^ (ℓ + m) * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
          • f_to_vec (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
              (selectTruncSeedInput accBits w bits numWin numP ((ℓ + m) + ℓ)
                (x.val + 2 ^ (ℓ + m) * y.val) s))

/-- The concrete welded good-pair EVENT set on the REAL welded Hilbert space `Fin(2^selectModexpDim)`. -/
noncomputable def ehWeldedGoodPairEvent (numP w bits numWin accBits ℓ m d : ℕ) :
    Finset (Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))) :=
  Finset.univ.filter (fun i => ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
    (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ i.val ∈ ehWeldedPairImage ℓ m d)

/-- **★★★ P1 — THE ACTUAL WELDED EVENT IS `eventProb` ON THE REAL WELDED HILBERT SPACE.**  `hActualEq`,
    DISCHARGED: the actual welded good-pair probability `ehWeldedGoodPairProbPlus` equals `EventStability.eventProb`
    of the concrete welded good-pair event set, evaluated on the concrete welded state `ehWeldedActualState`
    (`Fin(2^selectModexpDim)`).  No abstract `Dw`, no free event equality — pure reindex of the ALREADY-PROVEN
    raw two-register marginal.  Directly `ehWeldedGoodPair_marginal_eq_eventProb` at the welded `(dim, gid)`. -/
theorem ehWeldedGoodPairProbPlus_eq_eventProb (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W : ℕ) :
    ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W
      = EventStability.eventProb (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d)
          (fun i => ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W i 0) :=
  ehWeldedGoodPair_marginal_eq_eventProb (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
    (gidney25Dim accBits w bits numWin numP) ℓ m d
    (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W)

/-! ## §4. Instantiated additive capstone on the REAL welded dimension (only the embedded `φ` remains). -/

/-- **★★★ INSTANTIATED HDEG-FREE ADDITIVE CAPSTONE.**  The additive reduction with the ACTUAL welded objects
    plugged in: `Dw = 2^selectModexpDim` (CONCRETE), `ψ = ehWeldedActualState` (CONCRETE), `E = ehWeldedGoodPairEvent`
    (CONCRETE), and `hActualEq` DISCHARGED by `ehWeldedGoodPairProbPlus_eq_eventProb`.  The ONLY remaining
    hypotheses are the embedded ideal state `φ` on the SAME welded space, its normalization, the `ℓ²` distance
    `hdist`, and the ideal event-equality `hIdealEq` — the GEOMETRIC embedding obligation (the coherent
    modexp-uncomputation isometry `Fin(2^bits) ↪ Fin(2^selectModexpDim)`, multi-round).  NO `EHDegradationA2.transfer`,
    NO empirical assumption, NO abstract `Dw`, NO free ACTUAL event equality. -/
theorem ehWeldedDirectPlusSemanticSuccess_additive_of_embedding
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W r : ℕ)
    (φ : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)) → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hψnorm : ∑ i, Complex.normSq
      (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0) ≤ 1)
    (hφnorm : ∑ i, Complex.normSq (φ i) ≤ 1)
    (hdist : ∑ i, Complex.normSq
      (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0 - φ i)
        ≤ η)
    (hIdealEq : EventStability.eventProb (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d) φ
      = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) - 2 * Real.sqrt η
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W :=
  ehWeldedDirectPlusSemanticSuccess_additive_of_commonHilbert P ainvssOf numP w bits numWin g h N ℓ m d M
    accBits t W r
    (fun i => ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0)
    φ (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d) η hη hψnorm hφnorm hdist
    (ehWeldedGoodPairProbPlus_eq_eventProb P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W).symm
    hIdealEq h_pow h_period hr h_min hN hbitsN hnwR hℓ hm hd0 hdlt

/-! ## §5. Discharging `hψnorm` on the concrete welded state (P3). -/

/-- The uniform EH amplitude is normalized over the two exponent registers: `∑_{x,y} ‖ehUniformAmp‖² = 1`. -/
theorem ehUniformAmp_normSq_sum (ℓ m : ℕ) :
    ∑ x : Fin (2 ^ (ℓ + m)), ∑ y : Fin (2 ^ ℓ),
        Complex.normSq (ehUniformAmp ℓ m (x.val + 2 ^ (ℓ + m) * y.val)) = 1 := by
  have hval : ∀ z : ℕ, Complex.normSq (ehUniformAmp ℓ m z) = ((2 : ℝ) ^ (2 * ℓ + m))⁻¹ := by
    intro z; unfold ehUniformAmp
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ((2 ^ (ℓ + m) : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ + m) by push_cast; ring,
      show ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ by push_cast; ring,
      ← mul_assoc, ← pow_add, show ℓ + m + ℓ = 2 * ℓ + m by ring]
  exact mul_inv_cancel₀ (by positivity)

/-- **★ `hψnorm` DISCHARGED.**  The concrete actual welded state `ehWeldedActualState` (with the uniform EH
    amplitude) is a UNIT vector — directly `ehPeriodFindingCircuitBR_postIQFT_normSq_one` (the welded circuit is
    unitary; the uniform `(x,y,s)` input is normalized). -/
theorem ehWeldedActualState_normSq_eq_one (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hℓm : 0 < ℓ + m) (hℓpos : 0 < ℓ) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1)) :
    ∑ i, Complex.normSq
        (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0)
      = 1 := by
  unfold ehWeldedActualState
  exact ehPeriodFindingCircuitBR_postIQFT_normSq_one P ainvssOf numP w bits numWin g N (ℓ + m) ℓ d M
    accBits t hnumP hw hbits haccBits h2t hℓm hℓpos (ehUniformAmp ℓ m) W hW hWfit
    (ehUniformAmp_normSq_sum ℓ m)

/-- **★★★ INSTANTIATED ADDITIVE CAPSTONE with `hψnorm` DISCHARGED.**  As `…_of_embedding`, but the actual-side
    normalization `hψnorm` is DISCHARGED from the welded circuit hypotheses via `ehWeldedActualState_normSq_eq_one`.
    The remaining hypotheses are ONLY the embedded ideal `φ`, its normalization `hφnorm`, the `ℓ²` distance
    `hdist`, and the ideal event-equality `hIdealEq` — the geometric embedding obligation. -/
theorem ehWeldedDirectPlusSemanticSuccess_additive_of_embedding_normalized
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g h N ℓ m d M accBits t : ℕ) (W r : ℕ)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (hW : 0 < W) (hWfit : W ≤ 2 ^ (accBits + 1))
    (φ : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)) → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hφnorm : ∑ i, Complex.normSq (φ i) ≤ 1)
    (hdist : ∑ i, Complex.normSq
      (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0 - φ i)
        ≤ η)
    (hIdealEq : EventStability.eventProb (ehWeldedGoodPairEvent numP w bits numWin accBits ℓ m d) φ
      = ehGroupPlusGoodPairProbBornAll ℓ m d g h N bits)
    (h_pow : h ≡ g ^ d [MOD N]) (h_period : g ^ r ≡ 1 [MOD N]) (hr : 0 < r)
    (h_min : ∀ s, 0 < s → s < r → ¬ (g ^ s ≡ 1 [MOD N])) (hN : 0 < N) (hbitsN : N ≤ 2 ^ bits)
    (hnwR : 2 ^ (ℓ + m) + 2 ^ ℓ * d ≤ r) (hℓ : 1 ≤ ℓ) (hm : 2 ≤ m) (hd0 : 0 < d) (hdlt : d < 2 ^ m) :
    (1 / 8 : ℝ) - 2 * Real.sqrt η
      ≤ ehWeldedGoodPairProbPlus P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W := by
  have hψnorm : ∑ i, Complex.normSq
      (ehWeldedActualState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0) ≤ 1 :=
    le_of_eq (ehWeldedActualState_normSq_eq_one P ainvssOf numP w bits numWin g N ℓ m d M accBits t W
      hnumP hw hbits haccBits h2t (by omega) (by omega) hW hWfit)
  exact ehWeldedDirectPlusSemanticSuccess_additive_of_embedding P ainvssOf numP w bits numWin g h N ℓ m d M
    accBits t W r φ η hη hψnorm hφnorm hdist hIdealEq h_pow h_period hr h_min hN hbitsN hnwR hℓ hm hd0 hdlt

#verify_clean decoderGoodProb_eq_eventProb
#verify_clean ehWeldedDirectPlusSemanticSuccess_additive_of_commonHilbert
#verify_clean ehWeldedDirectPlusSemanticSuccess_additive_of_overlap
#verify_clean ehWeldedPairMap_injective
#verify_clean ehWeldedPairImage_sum
#verify_clean ehWeldedGoodPair_marginal_eq_eventProb
#verify_clean ehWeldedGoodPairProbPlus_eq_eventProb
#verify_clean ehWeldedDirectPlusSemanticSuccess_additive_of_embedding
#verify_clean ehUniformAmp_normSq_sum
#verify_clean ehWeldedActualState_normSq_eq_one
#verify_clean ehWeldedDirectPlusSemanticSuccess_additive_of_embedding_normalized

end FormalRV.CFS
