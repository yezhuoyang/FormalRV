/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist — Round 42: the UNITARY-SAFE `pmDist` route toward a
  post-QFT semantic success bridge on the literal two-base folded oracle.

  Round 41 gave a PRE-QFT measured bound via `normSqDist`, which is invariant under basis PERMUTATIONS but NOT
  under a general unitary (so it cannot pass through the QFT).  This file switches to the genuine ℓ² distance
  `pmDist` (`FormalRV.Shor.Approx.pmDist`), which IS unitary-invariant (`pmDist_matrix_unitary_invariant`),
  and:
   A. `pmDist_permState_invariant` + `pmDist_le_of_dataRelabel_masses` — the reusable off-bad→`pmDist` bridge
      (`≤ sqrt(4·W)`), reusing `PmDistLocalDeviation.pmDist_le_of_agree_off`.
   B. `ehWindowInPlaceReduced_onePass_twoCoset_pmDist_le_R` — the one-pass two-coset `pmDist` bound on the
      literal `uc_eval (…ehWindowInPlaceReduced…)`.
   C. `ehTwoBaseWindowedInPlaceReducedFold_pmDist_le` — the telescoped t-pass `pmDist` bound on the literal
      two-base folded gate vs. the EH-target ideal state (`gate_uc_eval_pmDist_invariant` isometry +
      `pmDist_triangle`; no `normSqDist`).

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFold.EHTwoBaseFold
import FormalRV.Shor.GidneyInPlace.Deviation.Engine.PmDistLocalDeviation
import FormalRV.Shor.GidneyInPlace.Deviation.Engine.PmDistTelescope

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.SQIRPort (QState prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx jointIdx_eq_finProdFinEquiv)
open FormalRV.Shor.Approx (pmDist pmNorm pmDist_triangle pmDist_matrix_unitary_invariant pmDist_nonneg)
open FormalRV.Shor.GidneyInPlace.E2SuccessDeviation (prob_success_weighted_diff_le_two_dist)
open FormalRV.Shor.GidneyInPlace.PmDistLocalDeviation (pmDist_le_of_agree_off)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff)
open FormalRV.Shor.WindowedCircuit (expTopIdx eBaseDefault)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (cosetBandSwap cosetBand_quot_eq)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced ehWindowInPlaceReduced_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwoExpSuperR cosetBandStateTwoIdealSuperR twoCosetDataBadY
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold
  (foldIdealState ehWindowInPlaceReducedFold ehWindowInPlaceReducedFold_uc_eval_succ
   foldIdealState_onePass mulResidue_lt ehWindowInPlaceReducedFold_wellTyped)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (mulResidue)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold
  (mixedSchedule mixedInvSchedule mixedSchedule_pairing cFlat cFlat_normSq_sum
   ehTwoBaseWindowedInPlaceReducedFold twoBaseFoldIdealTargetState foldIdealState_mixedSchedule_eq_twoBaseTarget)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT twoRegQFT twoRegQFT_wellTyped wellTyped_map_qubits_id_embed)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetPostQFT (postqft_dim_eq)

/-! ### Deliverable A — the reusable off-bad → `pmDist` bridge. -/

/-- **★ `pmDist` is invariant under a basis permutation** (`permState` reindexes the ℓ² sum). -/
theorem pmDist_permState_invariant {dim : Nat} (σ : Equiv.Perm (Fin dim)) (s₁ s₂ : QState dim) :
    pmDist (permState σ s₁) (permState σ s₂) = pmDist s₁ s₂ := by
  unfold pmDist permState
  congr 1
  exact Equiv.sum_comp σ (fun i => Complex.normSq (s₁ i 0 - s₂ i 0))

/-- **★★ Deliverable A — off-bad data-relabel agreement (`σ=1`) + two total bad masses `≤ W` ⇒ `pmDist ≤ sqrt(4W)`.**
    The `pmDist` analogue of `EHWindowInPlaceFold.normSqDist_le_of_dataRelabel_masses`: the double-sum masses over
    `Finset.univ ×ˢ badY` (`jointIdx`-image) ARE the Born weights on the full-dim bad set, off which the states
    agree; then `PmDistLocalDeviation.pmDist_le_of_agree_off`. -/
theorem pmDist_le_of_dataRelabel_masses {m full : Nat} (h : m ∣ full)
    (s₁ s₂ : QState full) (badY : Finset (Fin (full / m)))
    (hagree : DataRelabelAgreeOff h s₁ s₂ 1 badY) (W : ℝ)
    (hw1 : (∑ x : Fin m, ∑ y ∈ badY, Complex.normSq (s₁ (jointIdx h x y) 0)) ≤ W)
    (hw2 : (∑ x : Fin m, ∑ y ∈ badY, Complex.normSq (s₂ (jointIdx h x y) 0)) ≤ W) :
    pmDist s₁ s₂ ≤ Real.sqrt (4 * W) := by
  classical
  have hinj : Function.Injective (fun p : Fin m × Fin (full / m) => jointIdx h p.1 p.2) := by
    intro p q hpq
    have hpq2 : jointIdx h p.1 p.2 = jointIdx h q.1 q.2 := hpq
    rw [jointIdx_eq_finProdFinEquiv, jointIdx_eq_finProdFinEquiv] at hpq2
    exact finProdFinEquiv.injective (Fin.cast_injective _ hpq2)
  set B : Finset (Fin full) := (Finset.univ ×ˢ badY).image (fun p => jointIdx h p.1 p.2) with hB
  have hbw : ∀ (s : QState full), bornWeightOn s B
      = ∑ x : Fin m, ∑ y ∈ badY, Complex.normSq (s (jointIdx h x y) 0) := by
    intro s
    unfold bornWeightOn
    rw [hB, Finset.sum_image (fun p _ q _ hpq => hinj hpq), Finset.sum_product]
  have hsurj : Function.Surjective (fun p : Fin m × Fin (full / m) => jointIdx h p.1 p.2) := by
    have hcard : Fintype.card (Fin m × Fin (full / m)) = Fintype.card (Fin full) := by
      simp [Fintype.card_prod, Nat.mul_div_cancel' h]
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).surjective
  have hagreeB : ∀ i, i ∉ B → s₁ i 0 = s₂ i 0 := by
    intro i hi
    obtain ⟨p, rfl⟩ := hsurj i
    have hy : p.2 ∉ badY := fun hmem =>
      hi (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
    simpa using hagree p.1 p.2 hy
  exact pmDist_le_of_agree_off s₁ s₂ B W hagreeB (by rw [hbw]; exact hw1) (by rw [hbw]; exact hw2)

/-- **★ `uc_eval` of a well-typed `Gate` is a `pmDist` isometry** (`pmDist_matrix_unitary_invariant` +
    `uc_eval_unitary_of_wellTyped`). -/
theorem gate_uc_eval_pmDist_invariant (g : Gate) (dim : Nat) (hwt : Gate.WellTyped dim g)
    (s₁ s₂ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    pmDist (uc_eval (Gate.toUCom dim g) * s₁) (uc_eval (Gate.toUCom dim g) * s₂) = pmDist s₁ s₂ :=
  pmDist_matrix_unitary_invariant (uc_eval (Gate.toUCom dim g))
    (FormalRV.Framework.uc_eval_unitary_of_wellTyped (Gate.toUCom dim g)
      (FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped dim g hwt)) s₁ s₂

/-! ### Deliverable B — the one-pass two-coset `pmDist` bound on the literal gate. -/

/-- **★★ Deliverable B — the ONE-PASS two-coset `pmDist` distance** on the literal
    `uc_eval (…ehWindowInPlaceReduced…)`: `≤ sqrt(4·((∑ₑ‖c e‖²)·(2·numWin/2^cm)))`.  Feeds the Round-36
    off-bad agreement + the Round-37 masses into `pmDist_le_of_dataRelabel_masses` (through the `cosetBandSwap`
    swap, transported back by `pmDist_permState_invariant`). -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_pmDist_le_R
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
        (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
      ≤ Real.sqrt (4 * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  have hd := pmDist_le_of_dataRelabel_masses (pow_dvd_pow 2 hle)
    (permState (cosetBandSwap wE wM bits numWin numExpWin)
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
          (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
        * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c))
    (permState (cosetBandSwap wE wM bits numWin numExpWin)
      (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c))
    ((twoCosetDataBadY wE wM bits numWin numExpWin N cm).image
      (Fin.cast (cosetBand_quot_eq wE wM bits numWin numExpWin).symm))
    (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R wE wM bits g_k g_kinv N numWin
      numExpWin cm k R c hwM hk hwEM hb1 hbits hN hnw hR (by omega) hgg hle)
    ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm))
    (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R wE wM bits g_k g_kinv N numWin numExpWin
      cm k R c hwM hk hwEM hb1 hbits hN hnw hR hgg hbudget hle)
    (ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R wE wM bits g_k N numWin numExpWin cm k
      R c hbits hN hnw hbudget hle)
  rwa [pmDist_permState_invariant] at hd

/-! ### Deliverable C — the telescoped `pmDist` bound on the literal two-base folded gate. -/

/-- **★★ The GENERAL fold `pmDist` telescope**: `t` passes deviate from the ideal residue trajectory by
    `≤ t·sqrt(4·((∑ₑ‖c e‖²)·(2·numWin/2^cm)))`.  Induction composing the one-pass `pmDist` bound (B) via
    `pmDist_triangle` + the gate isometry `gate_uc_eval_pmDist_invariant`; NO `normSqDist` (unitary-safe). -/
theorem ehWindowInPlaceReducedFold_pmDist_le
    (wE wM bits N numWin numExpWin cm : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (t : Nat) (ht : t ≤ numExpWin) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReducedFold wE wM bits N numWin t gSchedule ginvSchedule))
          * foldIdealState wE wM bits numWin numExpWin N cm gSchedule c 0)
        (foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t)
      ≤ (t : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  revert ht
  induction t with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul]
    rw [show ehWindowInPlaceReducedFold wE wM bits N numWin 0 gSchedule ginvSchedule = Gate.I from rfl,
      Gate.toUCom_I, uc_eval_ID_eq_one (by unfold expTopIdx; omega), Matrix.one_mul]
    unfold pmDist; simp
  | succ t ih =>
    intro ht
    have htlt : t < numExpWin := by omega
    have IH := ih (by omega)
    rw [ehWindowInPlaceReducedFold_uc_eval_succ]
    refine le_trans (pmDist_triangle _
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
          (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t))
        * foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t) _) ?_
    rw [gate_uc_eval_pmDist_invariant
      (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t)
      (expTopIdx wE wM bits numWin numExpWin)
      (ehWindowInPlaceReduced_wellTyped wE wM bits (gSchedule t) (ginvSchedule t) N numWin numExpWin t
        (expTopIdx wE wM bits numWin numExpWin) hwEM hb1 hbits htlt (le_refl _))]
    have hsecond : pmDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t))
          * foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t)
        (foldIdealState wE wM bits numWin numExpWin N cm gSchedule c (t + 1))
      ≤ Real.sqrt (4 * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
      rw [← foldIdealState_onePass wE wM bits numWin numExpWin N cm gSchedule c t]
      exact ehWindowInPlaceReduced_onePass_twoCoset_pmDist_le_R wE wM bits (gSchedule t) (ginvSchedule t)
        N numWin numExpWin cm t (fun e => mulResidue wE gSchedule N e t) c hwM htlt hwEM hb1 hbits hN hnw
        (fun e => mulResidue_lt wE gSchedule N e t hN1) (hpair t) hbudget hle
    have hcast : ((t : ℝ) + 1)
        * Real.sqrt (4 * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm)))
      = (t : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm)))
        + Real.sqrt (4 * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm))) := by ring
    push_cast
    linarith [IH, hsecond, hcast]

/-- **★★★ Deliverable C — the TWO-BASE folded gate `pmDist` bound** vs. the EH-target ideal state
    `twoBaseFoldIdealTargetState`: `≤ (nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))`.  The literal
    `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFold)` appears on the LHS; unitary-safe (`pmDist`). -/
theorem ehTwoBaseWindowedInPlaceReducedFold_pmDist_le
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2)) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
            (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
          * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2) (cFlat wE nE2 c) 0)
        (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c)
      ≤ (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
            ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  rw [← foldIdealState_mixedSchedule_eq_twoBaseTarget wE wM bits numWin nE1 nE2 N cm g y_inv c hN hnE1,
    ← cFlat_normSq_sum wE nE1 nE2 c]
  exact ehWindowInPlaceReducedFold_pmDist_le wE wM bits N numWin (nE1 + nE2) cm (mixedSchedule g y_inv wE nE2)
    (mixedInvSchedule ginv y_inv_inv wE nE2) (cFlat wE nE2 c) hwM hwEM hb1 hbits hN hnw hN1
    (mixedSchedule_pairing g ginv y_inv y_inv_inv wE nE2 N hgg hyi) hbudget hle (nE1 + nE2) (le_refl _)

/-! ### Deliverable D (core) — the deviation survives the coherent two-register QFT (`pmDist`). -/

/-- **★ `pmDist` is invariant under a `colReindex` dimension cast** (a `Fin.cast` reindex of the ℓ² sum). -/
theorem pmDist_colReindex_invariant {A B : Nat} (h : A = B)
    (s₁ s₂ : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) :
    pmDist (colReindex h s₁) (colReindex h s₂) = pmDist s₁ s₂ := by
  unfold pmDist colReindex
  congr 1
  exact Equiv.sum_comp (finCongr (congrArg (2 ^ ·) h).symm)
    (fun i => Complex.normSq (s₁ i 0 - s₂ i 0))

/-- **★ The lifted two-register control QFT is well-typed** (`map_qubits`-embed of `twoRegQFT`). -/
theorem liftedTwoRegQFT_wellTyped (a b t : Nat) (ha : 0 < a) (hb : 0 < b) :
    UCom.WellTyped ((a + b) + t) (liftedTwoRegQFT a b t) :=
  wellTyped_map_qubits_id_embed (Nat.le_add_right (a + b) t) (twoRegQFT a b)
    (twoRegQFT_wellTyped a b ha hb)

/-- **★★★ Deliverable D (core) — the TWO-BASE deviation SURVIVES the coherent two-register QFT.**  Applying
    `uc_eval (liftedTwoRegQFT (nE1·wE) (nE2·wE) eBaseDefault)` (TWO independent control-register inverse-QFTs,
    matching GE2021's two exponents) to the `colReindex`/`cosetBandSwap`-cast physical and ideal states leaves
    the `pmDist` bound unchanged (`pmDist_matrix_unitary_invariant` + `pmDist_colReindex_invariant` +
    `pmDist_permState_invariant`), so the two-base folded oracle followed by the QFT stays within
    `(nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))` of the ideal — the key step `normSqDist` could not take. -/
theorem ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2)) :
    pmDist
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
                (by rw [← Nat.add_mul])).symm
              (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                    (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                  * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                      (cFlat wE nE2 c) 0)))
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
                (by rw [← Nat.add_mul])).symm
              (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c)))
      ≤ (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
            ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  rw [pmDist_matrix_unitary_invariant (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)))
      (FormalRV.Framework.uc_eval_unitary_of_wellTyped _
        (liftedTwoRegQFT_wellTyped (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
          (Nat.mul_pos hnE1 hwE) (Nat.mul_pos hnE2 hwE))),
    pmDist_colReindex_invariant, pmDist_permState_invariant]
  exact ehTwoBaseWindowedInPlaceReducedFold_pmDist_le wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm c
    hwM (by omega) hb1 hbits hN hnw hN1 hnE1 hgg hyi hbudget hle

/-! ### Deliverable B — the good-set probability transfer from `pmDist`. -/

/-- **★★ Deliverable B — a `pmDist` bound gives a summed good-outcome bound** (`≤ 2·pmDist`): instantiate
    `E2SuccessDeviation.prob_success_weighted_diff_le_two_dist` at the good-set INDICATOR weights.  Requires
    both states normalized (`pmNorm ≤ 1`). -/
theorem good_set_diff_le_two_pmDist {m full : Nat} (h : m ∣ full)
    (phys ideal : QState full) (hφ : pmNorm phys ≤ 1) (hψ : pmNorm ideal ≤ 1) (Good : Finset (Fin m)) :
    (∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector m x.val) ideal) - 2 * pmDist phys ideal
      ≤ ∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector m x.val) phys := by
  classical
  have hindic : ∀ (s : QState full),
      (∑ x : Fin m, (if x ∈ Good then (1 : ℝ) else 0)
          * prob_partial_meas (FormalRV.SQIRPort.basis_vector m x.val) s)
        = ∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector m x.val) s := by
    intro s
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hw := prob_success_weighted_diff_le_two_dist h (fun x => if x ∈ Good then (1 : ℝ) else 0)
    (fun x => by dsimp only; split <;> norm_num) (fun x => by dsimp only; split <;> norm_num)
    phys ideal hφ hψ
  simp only [] at hw
  rw [hindic phys, hindic ideal] at hw
  have := abs_le.mp hw
  linarith [this.1]

/-! ### Deliverable A (norms) — `pmNorm` invariances. -/

/-- `pmNorm v = pmDist v 0` — the norm is the distance to the zero state. -/
theorem pmNorm_eq_pmDist_zero {d : Nat} (v : QState d) :
    pmNorm v = pmDist v (0 : Matrix (Fin d) (Fin 1) ℂ) := by
  unfold pmNorm pmDist
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.zero_apply, sub_zero]

/-- **★ `pmNorm` is invariant under a basis permutation.** -/
theorem pmNorm_permState_invariant {dim : Nat} (σ : Equiv.Perm (Fin dim)) (s : QState dim) :
    pmNorm (permState σ s) = pmNorm s := by
  unfold pmNorm permState
  congr 1
  exact Equiv.sum_comp σ (fun i => Complex.normSq (s i 0))

/-- **★ `pmNorm` is invariant under a `colReindex` dimension cast.** -/
theorem pmNorm_colReindex_invariant {A B : Nat} (h : A = B) (s : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) :
    pmNorm (colReindex h s) = pmNorm s := by
  unfold pmNorm colReindex
  congr 1
  exact Equiv.sum_comp (finCongr (congrArg (2 ^ ·) h).symm) (fun i => Complex.normSq (s i 0))

/-- **★ `pmNorm` is preserved by a unitary matrix multiply** (`pmNorm (M·v) = pmNorm v`). -/
theorem pmNorm_matrix_unitary_invariant {d : Nat} (M : Matrix (Fin d) (Fin d) ℂ)
    (hU : M.conjTranspose * M = 1) (v : Matrix (Fin d) (Fin 1) ℂ) :
    pmNorm (M * v) = pmNorm v := by
  rw [pmNorm_eq_pmDist_zero (M * v), pmNorm_eq_pmDist_zero v]
  conv_lhs => rw [← Matrix.mul_zero M]
  exact pmDist_matrix_unitary_invariant M hU v 0

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmDist_permState_invariant
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmDist_le_of_dataRelabel_masses
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.gate_uc_eval_pmDist_invariant
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehWindowInPlaceReduced_onePass_twoCoset_pmDist_le_R
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehWindowInPlaceReducedFold_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmDist_colReindex_invariant
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.liftedTwoRegQFT_wellTyped
/-! ### Deliverable C — the POST-QFT MEASURED good-outcome bound on the literal two-base folded oracle. -/

/-- **★★★ Deliverable C — the POST-QFT MEASURED good-outcome bound.**  On the literal
    `uc_eval (liftedTwoRegQFT (nE1·wE) (nE2·wE) eBaseDefault) · colReindex … (permState cosetBandSwap
    (uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFold) · foldIdealState 0))`, the summed good-outcome
    physical probability dominates the ideal (`twoBaseFoldIdealTargetState`, whose residues are
    `ehModexpGroupTarget`) minus `2·(nE1+nE2)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))`.  Combines the post-QFT
    `pmDist` bound (D-core) with `good_set_diff_le_two_pmDist`; `pmNorm ≤ 1` propagates from the input through
    the unitary/cast/swap/gate by the `pmNorm` invariances. -/
theorem ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer
    (wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2))
    (hnorm_input : pmNorm (foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
        (cFlat wE nE2 c) 0) ≤ 1)
    (hnorm_ideal : pmNorm (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c) ≤ 1)
    (Good : Finset (Fin (2 ^ (nE1 * wE + nE2 * wE)))) :
    (∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
        (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
          * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
                (by rw [← Nat.add_mul])).symm
              (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))))
      - 2 * (↑(nE1 + nE2)) * Real.sqrt (4 * ((∑ x ∈ Finset.range ((2 ^ wE) ^ nE1),
          ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ Good, prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
          (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
            * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
                  (by rw [← Nat.add_mul])).symm
                (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                  (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                      (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                    * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                        (cFlat wE nE2 c) 0))) := by
  have hUqft : (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))).conjTranspose
      * uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)) = 1 :=
    FormalRV.Framework.uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin)
        (Nat.mul_pos hnE1 hwE) (Nat.mul_pos hnE2 hwE))
  have hUgate : (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
        (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))).conjTranspose
      * uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
        (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv)) = 1 :=
    FormalRV.Framework.uc_eval_unitary_of_wellTyped _
      (FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped _ _
        (ehWindowInPlaceReducedFold_wellTyped wE wM bits N numWin (nE1 + nE2) (nE1 + nE2)
          (expTopIdx wE wM bits numWin (nE1 + nE2)) (mixedSchedule g y_inv wE nE2)
          (mixedInvSchedule ginv y_inv_inv wE nE2) hwEM hb1 hbits (le_refl _) (le_refl _)))
  have hnp : pmNorm (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
        * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
              (by rw [← Nat.add_mul])).symm
            (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
              (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                  (ehTwoBaseWindowedInPlaceReducedFold wE wM bits N numWin nE1 nE2 g ginv y_inv y_inv_inv))
                * foldIdealState wE wM bits numWin (nE1 + nE2) N cm (mixedSchedule g y_inv wE nE2)
                    (cFlat wE nE2 c) 0))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUqft, pmNorm_colReindex_invariant, pmNorm_permState_invariant,
      pmNorm_matrix_unitary_invariant _ hUgate]
    exact hnorm_input
  have hni : pmNorm (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
        * colReindex (postqft_dim_eq wE wM bits numWin (nE1 + nE2) (nE1 * wE) (nE2 * wE)
              (by rw [← Nat.add_mul])).symm
            (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
              (twoBaseFoldIdealTargetState wE wM bits numWin nE1 nE2 N cm g y_inv c))) ≤ 1 := by
    rw [pmNorm_matrix_unitary_invariant _ hUqft, pmNorm_colReindex_invariant, pmNorm_permState_invariant]
    exact hnorm_ideal
  have hgood := good_set_diff_le_two_pmDist
    (pow_dvd_pow 2 (Nat.le_add_right (nE1 * wE + nE2 * wE) (eBaseDefault wE wM bits numWin))) _ _ hnp hni Good
  have hpm := ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le wE wM bits N numWin nE1 nE2 g ginv
    y_inv y_inv_inv cm c hwE hwM hb1 hbits hN hnw hN1 hnE1 hnE2 hgg hyi hbudget hle
  linarith [hgood, hpm]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.good_set_diff_le_two_pmDist
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.ehTwoBaseWindowedInPlaceReducedFold_post_qft_measured_good_transfer
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_eq_pmDist_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_permState_invariant
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_colReindex_invariant
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist.pmNorm_matrix_unitary_invariant

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist
