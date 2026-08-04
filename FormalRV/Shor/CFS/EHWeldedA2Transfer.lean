/-
  FormalRV.Shor.CFS.EHWeldedA2Transfer — cont-87: REDUCE the Gidney25 A2 success transfer (τ route) to a
  physically-aligned ideal-state overlap obligation, discharging ALL probability/stability algebra.

  The A2 `transfer` field `(1 − pDeviant)·idealTauPlusSuccessMass ≤ ehWeldedTauSuccessMass` is currently an
  ASSUMPTION.  Here we build it from the PROVEN `EventStability.eventProb_stable_of_overlap` (Cauchy–Schwarz),
  leaving ONLY the physical hypotheses (states, event-equalities, overlap deficit).  Nothing is faked — the
  support-mismatched `ehEmbeddedIdealPlusState` is NOT used as a distance/overlap witness.

  Canonical shape is ADDITIVE (`ideal − 2√(2δ) ≤ actual`, no division); the multiplicative `(1−pDeviant)` form is a
  corollary requiring a POSITIVE lower bound `idealFloor` on the ideal mass (never divide by `idealMass` itself).

  Remaining physical objects (NAMED, not constructed here — the honest residual):
    • `ehPhysIdealTauState`                            — a physically-aligned ideal τ state (support ALIGNED with the
      actual welded state, NOT the scratch-mismatched `ehEmbeddedIdealPlusState`);
    • `ehPhysIdealTauState_event_eq_idealTauPlusSuccessMass` — its τ-event Born mass = `idealTauPlusSuccessMass`;
    • `ehWeldedActualState_event_eq_ehWeldedTauSuccessMass`  — the actual-side τ event equality (τ analogue of the
      proven EH-good `ehWeldedGoodPair_marginal_eq_eventProb`);
    • `ehActual_vs_physIdeal_overlap_bound`           — overlap deficit `1 − Re⟨φ,ψ⟩ ≤ δ` (from Leg-A + IQFT
      overlap transport).
-/
import FormalRV.Shor.CFS.EHEventStability
import FormalRV.Shor.CFS.EHWeldedEndToEndTau
import FormalRV.Shor.CFS.EHCommonHilbertBridge
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

namespace FormalRV.CFS

open FormalRV.CFS.EventStability
open FormalRV.Framework
open scoped BigOperators

/-! ## §1. Generic transfer algebra (built on the PROVEN `eventProb_stable_of_overlap`). -/

/-- **★ ADDITIVE generic transfer (canonical).**  From normalized ideal `φ` / actual `ψ` with
    `eventProb E φ = idealMass`, `eventProb E ψ = actualMass`, and overlap deficit `1 − Re⟨φ,ψ⟩ ≤ δ`:
    `idealMass − 2√(2δ) ≤ actualMass`.  NO division.  Direct from `eventProb_stable_of_overlap`. -/
theorem A2_transfer_additive_of_overlap_generic {D : ℕ} (E : Finset (Fin D))
    (φ ψ : Fin D → ℂ) (idealMass actualMass δ : ℝ) (hδ : 0 ≤ δ)
    (hφ : ∑ i, Complex.normSq (φ i) = 1) (hψ : ∑ i, Complex.normSq (ψ i) = 1)
    (hev_φ : eventProb E φ = idealMass) (hev_ψ : eventProb E ψ = actualMass)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i) * ψ i).re ≤ δ) :
    idealMass - 2 * Real.sqrt (2 * δ) ≤ actualMass := by
  have h := eventProb_stable_of_overlap E φ ψ δ hδ hφ hψ hov
  rwa [hev_φ, hev_ψ] at h

/-- **★ MULTIPLICATIVE corollary** (only after a POSITIVE lower bound `idealFloor` on the ideal mass; NEVER divide
    by `idealMass`).  Under `0 < idealFloor ≤ idealMass`: `(1 − 2√(2δ)/idealFloor)·idealMass ≤ actualMass`. -/
theorem A2_transfer_multiplicative_of_overlap_generic {D : ℕ} (E : Finset (Fin D))
    (φ ψ : Fin D → ℂ) (idealMass actualMass idealFloor δ : ℝ) (hδ : 0 ≤ δ)
    (hφ : ∑ i, Complex.normSq (φ i) = 1) (hψ : ∑ i, Complex.normSq (ψ i) = 1)
    (hev_φ : eventProb E φ = idealMass) (hev_ψ : eventProb E ψ = actualMass)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i) * ψ i).re ≤ δ)
    (hfloor_pos : 0 < idealFloor) (hfloor_le : idealFloor ≤ idealMass) :
    (1 - 2 * Real.sqrt (2 * δ) / idealFloor) * idealMass ≤ actualMass := by
  have hadd := A2_transfer_additive_of_overlap_generic E φ ψ idealMass actualMass δ hδ hφ hψ hev_φ hev_ψ hov
  set s : ℝ := 2 * Real.sqrt (2 * δ) with hs
  have hs_nn : 0 ≤ s := by positivity
  have hkey : s ≤ (s / idealFloor) * idealMass := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfloor_pos]
    exact mul_le_mul_of_nonneg_left hfloor_le hs_nn
  have hexpand : (1 - s / idealFloor) * idealMass = idealMass - (s / idealFloor) * idealMass := by ring
  rw [hexpand]; linarith [hadd, hkey]

/-- **★ PURE additive→multiplicative floor algebra (`A2_multiplicative_of_additive`, single source of truth).**
    Given a proven ADDITIVE deficit endpoint `idealMass − dev ≤ actualMass` with `0 ≤ dev`, and a POSITIVE floor
    `0 < idealFloor ≤ idealMass` (NEVER divide by `idealMass` itself), conclude the MULTIPLICATIVE
    `(1 − dev/idealFloor)·idealMass ≤ actualMass`.  NO Cauchy–Schwarz / overlap objects here — this is exactly the
    probability algebra core inside `A2_transfer_multiplicative_of_overlap_generic` (`hkey`/`hexpand`/`linarith`),
    but taking `hadd` directly instead of deriving it from an overlap.  This is the ADDITIVE→MULTIPLICATIVE bridge
    (the user's ruling): `(c/idealFloor)·idealMass ≥ c` since `idealMass ≥ idealFloor`. -/
theorem mul_transfer_of_additive_floor {idealMass actualMass idealFloor dev : ℝ}
    (hadd : idealMass - dev ≤ actualMass) (hdev : 0 ≤ dev)
    (hfloor_pos : 0 < idealFloor) (hfloor_le : idealFloor ≤ idealMass) :
    (1 - dev / idealFloor) * idealMass ≤ actualMass := by
  have hkey : dev ≤ (dev / idealFloor) * idealMass := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfloor_pos]
    exact mul_le_mul_of_nonneg_left hfloor_le hdev
  have hexpand : (1 - dev / idealFloor) * idealMass = idealMass - (dev / idealFloor) * idealMass := by ring
  rw [hexpand]; linarith [hadd, hkey]

/-- **★★★ ADDITIVE→MULTIPLICATIVE A2-STRUCTURE bridge (deficit-generic).**  From ANY proven additive endpoint
    `idealTauPlusSuccessMass − dev ≤ ehWeldedTauSuccessMass` with `0 ≤ dev`, a positive floor
    `0 < idealFloor ≤ idealTauPlusSuccessMass`, and `dev ≤ idealFloor`, construct the
    `Gidney25A2SuccessTransferEHtau` structure with `pDeviant = dev/idealFloor` — the exact object
    `gidney25_welded_EH_end_to_end_via_ideal_tau` consumes.  The `transfer` field is GENUINELY derived from `hadd`
    via `mul_transfer_of_additive_floor`; NO `Gidney25A2SuccessTransferEHtau` (or its `transfer` field) is re-assumed. -/
theorem Gidney25A2SuccessTransferEHtau_of_additive
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ)
    (dev idealFloor : ℝ) (hdev : 0 ≤ dev)
    (hadd : idealTauPlusSuccessMass ℓ m d τ balancedJ - dev
      ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W τ balancedJ)
    (hfloor_pos : 0 < idealFloor) (hfloor_le : idealFloor ≤ idealTauPlusSuccessMass ℓ m d τ balancedJ)
    (hdev_small : dev ≤ idealFloor) :
    Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ
      (dev / idealFloor) where
  hpd_nonneg := by positivity
  hpd_le_one := by rw [div_le_one hfloor_pos]; exact hdev_small
  transfer := mul_transfer_of_additive_floor hadd hdev hfloor_pos hfloor_le

/-- **★★★ ADDITIVE→MULTIPLICATIVE bridge specialized to the `2√(2δ)` deficit** (the exact deficit shape of the
    A2 additive endpoint `ehPhiUnit_A2_transfer_unconditional`, with `δ := eps/S`).  From
    `idealTauPlusSuccessMass − 2√(2δ) ≤ actual`, a positive floor, and `2√(2δ) ≤ idealFloor`, produce the structure
    with `pDeviant = 2√(2δ)/idealFloor`. -/
theorem Gidney25A2SuccessTransferEHtau_of_additive_sqrt
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ)
    (δ idealFloor : ℝ)
    (hadd : idealTauPlusSuccessMass ℓ m d τ balancedJ - 2 * Real.sqrt (2 * δ)
      ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W τ balancedJ)
    (hfloor_pos : 0 < idealFloor) (hfloor_le : idealFloor ≤ idealTauPlusSuccessMass ℓ m d τ balancedJ)
    (hδ_small : 2 * Real.sqrt (2 * δ) ≤ idealFloor) :
    Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ
      (2 * Real.sqrt (2 * δ) / idealFloor) :=
  Gidney25A2SuccessTransferEHtau_of_additive P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ
    (2 * Real.sqrt (2 * δ)) idealFloor (by positivity) hadd hfloor_pos hfloor_le hδ_small

/-! ## §1a. IQFT / unitary OVERLAP TRANSPORT (the cont-88 missing lemma) — a well-typed circuit preserves the
    inner product `⟨φ,ψ⟩`, hence the overlap DEFICIT is invariant.  This is the transport that carries the Leg-A
    masked-window (pre-IQFT) overlap deficit to the post-IQFT welded-state overlap deficit `hov`.  Proved from the
    EXISTING `uc_eval_unitary_of_wellTyped` (`Uᴴ·U = 1`) — the inner-product sibling of `sum_normSq_uc_eval_preserved`. -/

/-- **★★★ INNER-PRODUCT PRESERVATION under a well-typed circuit** (`⟨U·φ, U·ψ⟩ = ⟨φ, ψ⟩`). -/
theorem sum_inner_uc_eval_preserved {dim : ℕ} (c : FormalRV.Framework.BaseUCom dim)
    (h : UCom.WellTyped dim c) (φ ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    ∑ i : Fin (2 ^ dim), starRingEnd ℂ ((uc_eval c * φ) i 0) * ((uc_eval c * ψ) i 0)
      = ∑ i : Fin (2 ^ dim), starRingEnd ℂ (φ i 0) * (ψ i 0) := by
  have key : ∀ (a b : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      (a.conjTranspose * b) 0 0 = ∑ i : Fin (2 ^ dim), starRingEnd ℂ (a i 0) * (b i 0) := by
    intro a b
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply, Complex.star_def]
  have huc : (uc_eval c * φ).conjTranspose * (uc_eval c * ψ) = φ.conjTranspose * ψ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (uc_eval c).conjTranspose, uc_eval_unitary_of_wellTyped c h, Matrix.one_mul]
  have h00 := congrArg (fun M => M 0 0) huc
  simp only [key (uc_eval c * φ) (uc_eval c * ψ), key φ ψ] at h00
  exact h00

/-- Real-part (overlap) form. -/
theorem sum_inner_re_uc_eval_preserved {dim : ℕ} (c : FormalRV.Framework.BaseUCom dim)
    (h : UCom.WellTyped dim c) (φ ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    ∑ i : Fin (2 ^ dim), (starRingEnd ℂ ((uc_eval c * φ) i 0) * ((uc_eval c * ψ) i 0)).re
      = ∑ i : Fin (2 ^ dim), (starRingEnd ℂ (φ i 0) * (ψ i 0)).re := by
  have hc := congrArg Complex.re (sum_inner_uc_eval_preserved c h φ ψ)
  rwa [Complex.re_sum, Complex.re_sum] at hc

/-- **★★★ OVERLAP-DEFICIT TRANSPORT (`hov` from the pre-IQFT Leg-A deficit).**  A well-typed circuit `c` preserves
    the overlap deficit: if the states `φ`, `ψ` have pre-`c` deficit `≤ δ`, then `uc_eval c · φ`, `uc_eval c · ψ`
    have post-`c` deficit `≤ δ`.  Instantiated at the two-register-IQFT suffix, this carries Leg A to `hov`. -/
theorem overlap_deficit_uc_eval_preserved {dim : ℕ} (c : FormalRV.Framework.BaseUCom dim)
    (h : UCom.WellTyped dim c) (φ ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (δ : ℝ)
    (hpre : 1 - ∑ i : Fin (2 ^ dim), (starRingEnd ℂ (φ i 0) * (ψ i 0)).re ≤ δ) :
    1 - ∑ i : Fin (2 ^ dim), (starRingEnd ℂ ((uc_eval c * φ) i 0) * ((uc_eval c * ψ) i 0)).re ≤ δ := by
  rwa [sum_inner_re_uc_eval_preserved c h φ ψ]

/-! ## §1b. Actual-side τ event equality (`hev_ψ` DISCHARGED — τ analogue of `ehWeldedGoodPair_marginal_eq_eventProb`). -/

/-- τ-good pair image over the balanced set: `{ j + 2^(ℓ+m)·k | j∈balancedJ, IdealTauGoodPairPlus ℓ m d τ j k }`. -/
noncomputable def ehWeldedTauPairImage (ℓ m d τ : ℕ) (balancedJ : Finset ℕ) : Finset ℕ :=
  ((balancedJ ×ˢ (Finset.univ : Finset (Fin (2 ^ ℓ)))).filter
    (fun p => IdealTauGoodPairPlus ℓ m d τ p.1 p.2.val)).image (fun p => p.1 + 2 ^ (ℓ + m) * p.2.val)

/-- The pairing is injective on `balancedJ ×ˢ univ` when `balancedJ ⊆ range 2^(ℓ+m)` (so `j < 2^(ℓ+m)`). -/
theorem ehWeldedTauPairMap_inj (ℓ m : ℕ) (balancedJ : Finset ℕ)
    (hsub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m))) :
    ∀ p ∈ (balancedJ ×ˢ (Finset.univ : Finset (Fin (2 ^ ℓ)))),
    ∀ q ∈ (balancedJ ×ˢ (Finset.univ : Finset (Fin (2 ^ ℓ)))),
    p.1 + 2 ^ (ℓ + m) * p.2.val = q.1 + 2 ^ (ℓ + m) * q.2.val → p = q := by
  intro p hp q hq h
  rw [Finset.mem_product] at hp hq
  have hpj : p.1 < 2 ^ (ℓ + m) := Finset.mem_range.mp (hsub hp.1)
  have hqj : q.1 < 2 ^ (ℓ + m) := Finset.mem_range.mp (hsub hq.1)
  have hP : 0 < 2 ^ (ℓ + m) := Nat.two_pow_pos (ℓ + m)
  have e1 : (p.1 + 2 ^ (ℓ + m) * p.2.val) % 2 ^ (ℓ + m) = p.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpj]
  have e2 : (q.1 + 2 ^ (ℓ + m) * q.2.val) % 2 ^ (ℓ + m) = q.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqj]
  have hjeq : p.1 = q.1 := by rw [← e1, ← e2, h]
  have hkeq : p.2.val = q.2.val := by
    have : 2 ^ (ℓ + m) * p.2.val = 2 ^ (ℓ + m) * q.2.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hP this
  exact Prod.ext hjeq (Fin.ext hkeq)

/-- Reindex: the guarded `(j∈balancedJ, k)` double sum of a decoder marginal collapses to the τ pair image sum. -/
theorem ehWeldedTauPairImage_sum (dim ℓ m d τ : ℕ) (balancedJ : Finset ℕ)
    (hsub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m))) (dec : ℕ → ℕ)
    (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ v ∈ ehWeldedTauPairImage ℓ m d τ balancedJ, decoderMarginalProb dim dec ψ v)
      = ∑ j ∈ balancedJ, ∑ k : Fin (2 ^ ℓ),
          if IdealTauGoodPairPlus ℓ m d τ j k.val then
            decoderMarginalProb dim dec ψ (j + 2 ^ (ℓ + m) * k.val) else 0 := by
  unfold ehWeldedTauPairImage
  rw [Finset.sum_image (fun p hp q hq h => ehWeldedTauPairMap_inj ℓ m balancedJ hsub p
        (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 h),
      Finset.sum_filter, Finset.sum_product]

/-- **★ ACTUAL-SIDE τ EVENT EQUALITY (generic).**  The welded τ-good marginal sum over `balancedJ` equals `eventProb`
    of the τ pair-image event set — for ANY welded state `ψ`. -/
theorem ehWeldedTauPair_marginal_eq_eventProb (dim gid ℓ m d τ : ℕ) (balancedJ : Finset ℕ)
    (hsub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m))) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ j ∈ balancedJ, ∑ k : Fin (2 ^ ℓ),
        if IdealTauGoodPairPlus ℓ m d τ j k.val then
          ehTwoRegMarginalProb dim gid (ℓ + m) ℓ ψ j k.val else 0)
      = eventProb
          (Finset.univ.filter
            (fun i : Fin (2 ^ dim) => ehRawPairVal dim gid (ℓ + m) ℓ i.val ∈ ehWeldedTauPairImage ℓ m d τ balancedJ))
          (fun i => ψ i 0) := by
  simp only [ehTwoRegMarginalProb]
  rw [← ehWeldedTauPairImage_sum dim ℓ m d τ balancedJ hsub (fun i => ehRawPairVal dim gid (ℓ + m) ℓ i) ψ]
  exact decoderGoodProb_eq_eventProb dim (fun i => ehRawPairVal dim gid (ℓ + m) ℓ i)
    (ehWeldedTauPairImage ℓ m d τ balancedJ) ψ

/-- The concrete welded τ-success EVENT on the REAL welded Hilbert space. -/
noncomputable def ehWeldedTauEvent (numP w bits numWin accBits ℓ m d τ : ℕ) (balancedJ : Finset ℕ) :
    Finset (Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))) :=
  Finset.univ.filter (fun i => ehRawPairVal (selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ))
    (gidney25Dim accBits w bits numWin numP) (ℓ + m) ℓ i.val ∈ ehWeldedTauPairImage ℓ m d τ balancedJ)

/-- **★★★ ACTUAL-SIDE τ EVENT EQUALITY, DISCHARGED (`hev_ψ`).**  `ehWeldedTauSuccessMass` equals `eventProb` of the
    concrete welded τ-event set on the concrete welded state `ehWeldedUniformState`.  τ analogue of the proven
    `ehWeldedGoodPairProbPlus_eq_eventProb` — a REAL proof, not an assumption. -/
theorem ehWeldedTauSuccessMass_eq_eventProb (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (amp : ℕ → ℂ) (W τ : ℕ) (balancedJ : Finset ℕ)
    (hsub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m))) :
    ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W τ balancedJ
      = eventProb (ehWeldedTauEvent numP w bits numWin accBits ℓ m d τ balancedJ)
          (fun i => ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t amp W i 0) := by
  unfold ehWeldedTauSuccessMass ehWeldedTauGoodMassPlus ehWeldedTauEvent
  exact ehWeldedTauPair_marginal_eq_eventProb _ _ ℓ m d τ balancedJ hsub _

/-! ## §2. τ-route instantiation — leaves ONLY the physical hypotheses. -/

/-- **★★ τ ADDITIVE REDUCTION.**  All probability/stability algebra discharged; the residual is exactly the four
    physical hypotheses (normalized `φ`/`ψ`, the two event-equalities, the overlap deficit).  Conclusion is the
    additive `idealTauPlusSuccessMass − 2√(2δ) ≤ ehWeldedTauSuccessMass`. -/
theorem Gidney25A2SuccessTransferEHtau_of_overlap_additive
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ)
    {D : ℕ} (E : Finset (Fin D)) (φ ψ : Fin D → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hφ : ∑ i, Complex.normSq (φ i) = 1) (hψ : ∑ i, Complex.normSq (ψ i) = 1)
    (hev_φ : eventProb E φ = idealTauPlusSuccessMass ℓ m d τ balancedJ)
    (hev_ψ : eventProb E ψ = ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W τ balancedJ)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i) * ψ i).re ≤ δ) :
    idealTauPlusSuccessMass ℓ m d τ balancedJ - 2 * Real.sqrt (2 * δ)
      ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
          (ehUniformAmp ℓ m) W τ balancedJ :=
  A2_transfer_additive_of_overlap_generic E φ ψ _ _ δ hδ hφ hψ hev_φ hev_ψ hov

/-- **★★ τ A2-STRUCTURE construction.**  Produces the actual `Gidney25A2SuccessTransferEHtau` structure (the exact
    object the canonical end-to-end theorem consumes) from the four physical hypotheses PLUS a positive ideal-mass
    floor `idealFloor` (e.g. `ekeraGoodFactor τ · ekeraBalancedFactor Δ tE τ` via the now-closed Lemmas 1/2) with
    `2√(2δ) ≤ idealFloor` (so `pDeviant ≤ 1`).  `pDeviant = 2√(2δ)/idealFloor` (the paper `ε/maskProp` shape).
    NO division by `idealTauPlusSuccessMass` itself. -/
theorem Gidney25A2SuccessTransferEHtau_of_overlap
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ)
    {D : ℕ} (E : Finset (Fin D)) (φ ψ : Fin D → ℂ) (δ idealFloor : ℝ) (hδ : 0 ≤ δ)
    (hφ : ∑ i, Complex.normSq (φ i) = 1) (hψ : ∑ i, Complex.normSq (ψ i) = 1)
    (hev_φ : eventProb E φ = idealTauPlusSuccessMass ℓ m d τ balancedJ)
    (hev_ψ : eventProb E ψ = ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t
      (ehUniformAmp ℓ m) W τ balancedJ)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i) * ψ i).re ≤ δ)
    (hfloor_pos : 0 < idealFloor) (hfloor_le : idealFloor ≤ idealTauPlusSuccessMass ℓ m d τ balancedJ)
    (hδ_small : 2 * Real.sqrt (2 * δ) ≤ idealFloor) :
    Gidney25A2SuccessTransferEHtau P ainvssOf numP w bits numWin g N ℓ m d M accBits t W τ balancedJ
      (2 * Real.sqrt (2 * δ) / idealFloor) where
  hpd_nonneg := by positivity
  hpd_le_one := by rw [div_le_one hfloor_pos]; exact hδ_small
  transfer := A2_transfer_multiplicative_of_overlap_generic E φ ψ _ _ idealFloor δ hδ hφ hψ hev_φ hev_ψ hov
    hfloor_pos hfloor_le

/-- **★★★★ τ ADDITIVE REDUCTION, `hev_ψ` DISCHARGED — the residual is EXACTLY the physically-aligned ideal state.**
    The actual-side event equality is proven internally (`ehWeldedTauSuccessMass_eq_eventProb`); the ONLY remaining
    hypotheses are the physically-aligned ideal state `φ` on the REAL welded space `Fin(2^selectModexpDim)`, its
    normalization `hφ`, its τ-event Born equality `hev_φ` (`eventProb (ehWeldedTauEvent) φ = idealTauPlusSuccessMass`),
    the actual-state normalization `hψ`, and the overlap deficit `hov` (`1 − Re⟨φ, ψ_actual⟩ ≤ δ`).  These four are the
    named `ehPhysIdealTauState` obligation — `φ` must be SUPPORT-ALIGNED with `ehWeldedUniformState` (NOT the
    support-mismatched `ehEmbeddedIdealPlusState`; the latter is invalid for `hov`). -/
theorem Gidney25A2SuccessTransferEHtau_of_physIdeal_additive
    (P : ℕ → ℕ) (ainvssOf : ℕ → ℕ → ℕ → ℕ)
    (numP w bits numWin g N ℓ m d M accBits t : ℕ) (W τ : ℕ) (balancedJ : Finset ℕ)
    (hsub : balancedJ ⊆ Finset.range (2 ^ (ℓ + m)))
    (φ : Fin (2 ^ selectModexpDim accBits w bits numWin numP ((ℓ + m) + ℓ)) → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hφ : ∑ i, Complex.normSq (φ i) = 1)
    (hψ : ∑ i, Complex.normSq
      (ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0) = 1)
    (hev_φ : eventProb (ehWeldedTauEvent numP w bits numWin accBits ℓ m d τ balancedJ) φ
      = idealTauPlusSuccessMass ℓ m d τ balancedJ)
    (hov : 1 - ∑ i, (starRingEnd ℂ (φ i)
        * ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0).re ≤ δ) :
    idealTauPlusSuccessMass ℓ m d τ balancedJ - 2 * Real.sqrt (2 * δ)
      ≤ ehWeldedTauSuccessMass P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W τ balancedJ := by
  have hev_ψ := (ehWeldedTauSuccessMass_eq_eventProb P ainvssOf numP w bits numWin g N ℓ m d M accBits t
    (ehUniformAmp ℓ m) W τ balancedJ hsub).symm
  exact A2_transfer_additive_of_overlap_generic (ehWeldedTauEvent numP w bits numWin accBits ℓ m d τ balancedJ)
    φ (fun i => ehWeldedUniformState P ainvssOf numP w bits numWin g N ℓ m d M accBits t (ehUniformAmp ℓ m) W i 0)
    _ _ δ hδ hφ hψ hev_φ hev_ψ hov

#verify_clean A2_transfer_additive_of_overlap_generic
#verify_clean A2_transfer_multiplicative_of_overlap_generic
#verify_clean mul_transfer_of_additive_floor
#verify_clean Gidney25A2SuccessTransferEHtau_of_additive
#verify_clean Gidney25A2SuccessTransferEHtau_of_additive_sqrt
#verify_clean sum_inner_uc_eval_preserved
#verify_clean overlap_deficit_uc_eval_preserved
#verify_clean ehWeldedTauSuccessMass_eq_eventProb
#verify_clean Gidney25A2SuccessTransferEHtau_of_overlap_additive
#verify_clean Gidney25A2SuccessTransferEHtau_of_overlap
#verify_clean Gidney25A2SuccessTransferEHtau_of_physIdeal_additive

end FormalRV.CFS

#verify_clean FormalRV.CFS.sum_inner_re_uc_eval_preserved
#verify_clean FormalRV.CFS.ehWeldedTauPairMap_inj
#verify_clean FormalRV.CFS.ehWeldedTauPairImage_sum
#verify_clean FormalRV.CFS.ehWeldedTauPair_marginal_eq_eventProb
