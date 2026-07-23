/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold — Round 39: the REAL multi-window MULTIPLICATIVE fold.

  Round 38 closed the two-coset POST-QFT summed transfer for ONE pass.  This file builds the genuine
  `Gate.seq`/`List.foldl` fold of `ehWindowInPlaceReduced` across windows `k = 0 … t-1`, carrying the
  MULTIPLICATIVE residue `mulResidue` (NOT the additive `foldedExpPass`, which is a proved guardrail), and
  bounds the t-pass deviation from the ideal residue trajectory.

  Deliverables:
   A. `ehWindowInPlaceReduced_onePass_twoCoset_normSqDist_le` — the one-pass distance ≤ (∑‖c e‖²)·(4·numWin/2^cm).
   B. `targetResidue_mulResidue_step` + `schedule_pow_inv_pairing` — the multiplicative recurrence weld.
   C. `ehWindowInPlaceReducedFold` (literal foldl gate) + `_succ`/`_wellTyped`/`_uc_eval_succ`.
   D. `foldIdealState` + `foldIdealState_onePass` — the ideal residue trajectory step.
   E. `ehWindowInPlaceReducedFold_normSqDist_le` — the t-pass deviation bound ≤ t·(∑‖c e‖²)·(4·numWin/2^cm).
   F. `foldIdealState_eq_modpow_state` — at t = numExpWin, the ideal residue is `g^e % N`.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetPostQFT
import FormalRV.Shor.CosetBornWeight
import FormalRV.Shor.GidneyInPlace.Gate.Spec.UCEvalBridge
import FormalRV.Shor.WindowedModNShor

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.SQIRPort (QState prob_partial_meas)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx normSqDist sum_jointIdx_eq jointIdx_eq_finProdFinEquiv)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState normSqDist_triangle normSqDist_perm_invariant)
open FormalRV.Shor.CosetBornWeight (bornWeightOn normSqDist_le_of_agree_off)
open FormalRV.Shor.GidneyInPlace.UCEvalBridge (gate_uc_eval_normSqDist_perm)
open FormalRV.Shor.GidneyInPlace.PhaseMarginalLift (DataRelabelAgreeOff)
open FormalRV.Shor.WindowedCircuit (expTopIdx eBaseDefault)
open FormalRV.Shor.WindowedArith (window)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced
  (cosetBandSwap cosetBand_quot_eq mulResidue mulResidue_eq_modpow)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReduced (ehWindowInPlaceReduced ehWindowInPlaceReduced_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwo cosetBandStateTwoExpSuperR cosetBandStateTwoIdealSuperR twoCosetDataBadY targetResidue
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_DataRelabelAgreeOff_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_phys_badMass_R
   ehWindowInPlaceReduced_onePass_twoCoset_pre_qft_ideal_badMass_R)

/-! ### Deliverable B — the multiplicative recurrence weld. -/

/-- **★ Deliverable B — the per-window forward-multiply step realises the `mulResidue` recurrence.**  Feeding
    `mulResidue … k` as the input residue to the fixed-branch `targetResidue` at base `gSchedule k` yields
    `mulResidue … (k+1)` — the ONE step the fold carries forward (pure `Nat.mul_comm` inside `% N`). -/
theorem targetResidue_mulResidue_step (wE : Nat) (gSchedule : ℕ → ℕ) (N e k : Nat) :
    targetResidue wE (gSchedule k) N e k (mulResidue wE gSchedule N e k)
      = mulResidue wE gSchedule N e (k + 1) := by
  show (gSchedule k) ^ window wE e k * mulResidue wE gSchedule N e k % N
      = mulResidue wE gSchedule N e k * (gSchedule k) ^ window wE e k % N
  rw [Nat.mul_comm]

/-- **★ Deliverable B — the per-window base schedule is self-inverse mod `N`.**  From the base pairing
    `g·ginv ≡ 1 (mod N)`, the geometric schedule `gSchedule k = g^((2^wE)^k)` and its inverse
    `ginvSchedule k = ginv^((2^wE)^k)` pair to `1` — the `hgg` hypothesis each `ehWindowInPlaceReduced` pass needs. -/
theorem schedule_pow_inv_pairing (g ginv N wE k : Nat) (hgg : g * ginv % N = 1) :
    g ^ ((2 ^ wE) ^ k) * ginv ^ ((2 ^ wE) ^ k) % N = 1 := by
  have hN1 : N ≠ 1 := by rintro rfl; simp [Nat.mod_one] at hgg
  rw [← mul_pow, Nat.pow_mod, hgg, one_pow, Nat.one_mod_eq_one.mpr hN1]

/-! ### Deliverable C — the literal folded gate `(List.range t).foldl (Gate.seq · (ehWindowInPlaceReduced · k)) I`. -/

/-- **★ Deliverable C — the REAL multi-window multiplicative fold gate.**  A LITERAL left-fold of
    `ehWindowInPlaceReduced` over windows `k = 0 … t-1`, each pass at base `gSchedule k` / inverse
    `ginvSchedule k`.  No recursive shadow state — the syntactic `Gate` is right here. -/
noncomputable def ehWindowInPlaceReducedFold (wE wM bits N numWin t : Nat) (gSchedule ginvSchedule : ℕ → ℕ) :
    Gate :=
  (List.range t).foldl
    (fun G k => Gate.seq G (ehWindowInPlaceReduced wE wM bits (gSchedule k) (ginvSchedule k) N numWin k))
    Gate.I

/-- **★ Deliverable C — the fold unfolding step.**  `fold (t+1) = Gate.seq (fold t) (ehWindowInPlaceReduced … t)`. -/
theorem ehWindowInPlaceReducedFold_succ (wE wM bits N numWin t : Nat) (gSchedule ginvSchedule : ℕ → ℕ) :
    ehWindowInPlaceReducedFold wE wM bits N numWin (t + 1) gSchedule ginvSchedule
      = Gate.seq (ehWindowInPlaceReducedFold wE wM bits N numWin t gSchedule ginvSchedule)
          (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t) := by
  unfold ehWindowInPlaceReducedFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **★ Deliverable C — the fold is well-typed** (per-window `ehWindowInPlaceReduced_wellTyped` via
    `wellTyped_foldl_seq_range`). -/
theorem ehWindowInPlaceReducedFold_wellTyped (wE wM bits N numWin t numExpWin dim : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ)
    (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits) (ht : t ≤ numExpWin)
    (hdim : expTopIdx wE wM bits numWin numExpWin ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedFold wE wM bits N numWin t gSchedule ginvSchedule) := by
  unfold ehWindowInPlaceReducedFold
  exact FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range _ t dim
    (by have := hdim; unfold expTopIdx at this; omega)
    (fun k hk => ehWindowInPlaceReduced_wellTyped wE wM bits (gSchedule k) (ginvSchedule k) N numWin
      numExpWin k dim hwEM hb1 hbits (by omega) hdim)

/-- **★ Deliverable C — the `uc_eval` unfolding step** (state-level, RIGHT-TO-LEFT `Gate.seq` orientation):
    applying `fold (t+1)` is applying `fold t` then the `t`-th pass. -/
theorem ehWindowInPlaceReducedFold_uc_eval_succ (wE wM bits N numWin t dim : Nat)
    (gSchedule ginvSchedule : ℕ → ℕ) (s : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    uc_eval (Gate.toUCom dim (ehWindowInPlaceReducedFold wE wM bits N numWin (t + 1) gSchedule ginvSchedule))
        * s
      = uc_eval (Gate.toUCom dim
            (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t))
          * (uc_eval (Gate.toUCom dim
              (ehWindowInPlaceReducedFold wE wM bits N numWin t gSchedule ginvSchedule)) * s) := by
  rw [ehWindowInPlaceReducedFold_succ]
  simp only [Gate.toUCom, uc_eval_seq]
  rw [Matrix.mul_assoc]

/-! ### Deliverable A — the one-pass `normSqDist` distance. -/

/-- **★ A reusable bridge: off-bad data-relabel agreement (`σ=1`) + two total bad-mass bounds ⇒ `normSqDist ≤ 2W`.**
    Packages `jointIdx`-reindexing (`sum_jointIdx_eq`) with `CosetBornWeight.normSqDist_le_of_agree_off`: the
    double-sum masses over `Finset.univ ×ˢ badY` (image under `jointIdx`) ARE the Born weights on the full-dim
    bad set, and `y ∉ badY` outcomes agree entrywise. -/
theorem normSqDist_le_of_dataRelabel_masses {m full : Nat} (h : m ∣ full)
    (s₁ s₂ : QState full) (badY : Finset (Fin (full / m)))
    (hagree : DataRelabelAgreeOff h s₁ s₂ 1 badY) (W : ℝ)
    (hw1 : (∑ x : Fin m, ∑ y ∈ badY, Complex.normSq (s₁ (jointIdx h x y) 0)) ≤ W)
    (hw2 : (∑ x : Fin m, ∑ y ∈ badY, Complex.normSq (s₂ (jointIdx h x y) 0)) ≤ W) :
    normSqDist s₁ s₂ ≤ 2 * W := by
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
  have hmain := normSqDist_le_of_agree_off s₁ s₂ B W hagreeB
    (by rw [hbw]; exact hw1) (by rw [hbw]; exact hw2)
  exact hmain

/-- **★★ Deliverable A — the ONE-PASS two-coset distance.**  From the Round-36 off-bad agreement (`σ=1`) and
    the two Round-37 total bad-mass bounds, the amplitude-square distance between the physical post-gate state
    and the ideal residue-shifted state is `≤ (∑ₑ‖c e‖²)·(4·numWin/2^cm)` (`= 2W`; the `4·` is `2·` from the
    two-coset joint bad set × `2·` from the `normSqDist` split).  Uses `permState` isometry invariance. -/
theorem ehWindowInPlaceReduced_onePass_twoCoset_normSqDist_le
    (wE wM bits g_k g_kinv N numWin numExpWin cm k : Nat) (R : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hk : k < numExpWin) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hnw : 0 < numWin) (hR : ∀ e, R e < N)
    (hgg : g_k * g_kinv % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin) :
    normSqDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits g_k g_kinv N numWin k))
          * cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm R c)
        (cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm g_k k R c)
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (4 * (numWin : ℝ) / 2 ^ cm) := by
  have hd := normSqDist_le_of_dataRelabel_masses (pow_dvd_pow 2 hle)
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
  rw [normSqDist_perm_invariant] at hd
  exact le_trans hd (le_of_eq (by ring))

/-! ### Deliverable D — the ideal residue trajectory. -/

/-- The multiplicative residue is always `< N` (for `1 < N`): `mulResidue 0 = 1 < N`, and every later step is
    a `% N` reduction. -/
theorem mulResidue_lt (wE : Nat) (gSchedule : ℕ → ℕ) (N e t : Nat) (hN1 : 1 < N) :
    mulResidue wE gSchedule N e t < N := by
  cases t with
  | zero => exact hN1
  | succ k => exact Nat.mod_lt _ (by omega)

/-- **★ Deliverable D — the ideal state after `t` passes** (the fold's ideal residue trajectory): the
    exponent superposition whose per-branch multiplicand residue is `mulResidue … t`. -/
noncomputable def foldIdealState (wE wM bits numWin numExpWin N cm : Nat) (gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (t : Nat) : Matrix (Fin (2 ^ expTopIdx wE wM bits numWin numExpWin)) (Fin 1) ℂ :=
  cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm (fun e => mulResidue wE gSchedule N e t) c

/-- **★ Deliverable D — the one-step ideal advance.**  The ideal state produced by ONE pass at window `k`
    (base `gSchedule k`) on the `k`-th ideal state is exactly the `(k+1)`-th ideal state — via the
    multiplicative recurrence weld `targetResidue_mulResidue_step`. -/
theorem foldIdealState_onePass (wE wM bits numWin numExpWin N cm : Nat) (gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (k : Nat) :
    cosetBandStateTwoIdealSuperR wE wM bits numWin numExpWin N cm (gSchedule k) k
        (fun e => mulResidue wE gSchedule N e k) c
      = foldIdealState wE wM bits numWin numExpWin N cm gSchedule c (k + 1) := by
  unfold foldIdealState cosetBandStateTwoIdealSuperR cosetBandStateTwoExpSuperR
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [targetResidue_mulResidue_step]

/-! ### Deliverable F — the single-base specialization at `t = numExpWin`. -/

/-- **★ Deliverable F — the final ideal state IS the `g^e % N` coset superposition.**  Using
    `mulResidue_eq_modpow` (valid on the support `e < (2^wE)^numExpWin` of the sum), the `numExpWin`-pass
    ideal residue trajectory lands on the paper's group target `g^e % N`. -/
theorem foldIdealState_eq_modpow_state (wE wM bits g N numWin numExpWin cm : Nat) (c : ℕ → ℂ)
    (hN : 0 < N) (hnum : 0 < numExpWin) :
    foldIdealState wE wM bits numWin numExpWin N cm (fun k => g ^ ((2 ^ wE) ^ k)) c numExpWin
      = cosetBandStateTwoExpSuperR wE wM bits numWin numExpWin N cm (fun e => g ^ e % N) c := by
  unfold foldIdealState cosetBandStateTwoExpSuperR
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Finset.mem_range] at he
  show c e • cosetBandStateTwo wE wM bits numWin numExpWin N cm 0
        (mulResidue wE (fun k => g ^ ((2 ^ wE) ^ k)) N e numExpWin) e
      = c e • cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (g ^ e % N) e
  rw [mulResidue_eq_modpow wE g N e numExpWin hN hnum he]

/-! ### Deliverable E — the `t`-pass deviation bound. -/

/-- **★★★ Deliverable E — the `t`-PASS deviation bound.**  Running the literal `t`-window fold on the initial
    ideal state deviates from the `t`-th ideal residue state by at most `t · (∑ₑ‖c e‖²)·(4·numWin/2^cm)`.
    Proof: induction on `t` composing the one-pass distance (Deliverable A) via `normSqDist_triangle` and the
    gate isometry `gate_uc_eval_normSqDist_perm`, advancing the ideal trajectory by `foldIdealState_onePass`. -/
theorem ehWindowInPlaceReducedFold_normSqDist_le
    (wE wM bits N numWin numExpWin cm : Nat) (gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wE + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : numExpWin * wE ≤ expTopIdx wE wM bits numWin numExpWin)
    (t : Nat) (ht : t ≤ numExpWin) :
    normSqDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReducedFold wE wM bits N numWin t gSchedule ginvSchedule))
          * foldIdealState wE wM bits numWin numExpWin N cm gSchedule c 0)
        (foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t)
      ≤ (t : ℝ) * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e))
          * (4 * (numWin : ℝ) / 2 ^ cm)) := by
  revert ht
  induction t with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul]
    rw [show ehWindowInPlaceReducedFold wE wM bits N numWin 0 gSchedule ginvSchedule = Gate.I from rfl,
      Gate.toUCom_I, uc_eval_ID_eq_one (by unfold expTopIdx; omega), Matrix.one_mul]
    unfold normSqDist; simp
  | succ t ih =>
    intro ht
    have htlt : t < numExpWin := by omega
    have IH := ih (by omega)
    rw [ehWindowInPlaceReducedFold_uc_eval_succ]
    refine le_trans (normSqDist_triangle _
      (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
          (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t))
        * foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t) _) ?_
    rw [gate_uc_eval_normSqDist_perm
      (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t)
      (expTopIdx wE wM bits numWin numExpWin)
      (ehWindowInPlaceReduced_wellTyped wE wM bits (gSchedule t) (ginvSchedule t) N numWin numExpWin t
        (expTopIdx wE wM bits numWin numExpWin) hwEM hb1 hbits htlt (le_refl _))]
    have hsecond : normSqDist
        (uc_eval (Gate.toUCom (expTopIdx wE wM bits numWin numExpWin)
            (ehWindowInPlaceReduced wE wM bits (gSchedule t) (ginvSchedule t) N numWin t))
          * foldIdealState wE wM bits numWin numExpWin N cm gSchedule c t)
        (foldIdealState wE wM bits numWin numExpWin N cm gSchedule c (t + 1))
      ≤ (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (4 * (numWin : ℝ) / 2 ^ cm) := by
      rw [← foldIdealState_onePass wE wM bits numWin numExpWin N cm gSchedule c t]
      exact ehWindowInPlaceReduced_onePass_twoCoset_normSqDist_le wE wM bits (gSchedule t) (ginvSchedule t)
        N numWin numExpWin cm t (fun e => mulResidue wE gSchedule N e t) c hwM htlt hwEM hb1 hbits hN hnw
        (fun e => mulResidue_lt wE gSchedule N e t hN1) (hpair t) hbudget hle
    have hcast : ((t : ℝ) + 1)
        * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (4 * (numWin : ℝ) / 2 ^ cm))
      = (t : ℝ)
          * ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (4 * (numWin : ℝ) / 2 ^ cm))
        + ((∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), Complex.normSq (c e)) * (4 * (numWin : ℝ) / 2 ^ cm)) := by
      ring
    push_cast
    linarith [IH, hsecond, hcast]

-- Round 39 — the multi-window multiplicative fold: residue weld (B), the literal folded gate + structural
-- theorems (C), the one-pass distance (A), the ideal trajectory (D), the t-pass deviation bound (E), and the
-- single-base specialization (F).  All axioms ⊆ {propext, Classical.choice, Quot.sound}.
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.targetResidue_mulResidue_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.schedule_pow_inv_pairing
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_uc_eval_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.normSqDist_le_of_dataRelabel_masses
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReduced_onePass_twoCoset_normSqDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.mulResidue_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState_onePass
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.foldIdealState_eq_modpow_state
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold.ehWindowInPlaceReducedFold_normSqDist_le

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold
