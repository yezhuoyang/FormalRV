/-
  FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase — the HBITS-FREE variable-width (partial-window)
  multiplicative fold of the NEW gate `ehWindowInPlaceReducedAtMul` across exponent windows, and its
  `pmDist` telescope, culminating in the TWO-BASE folded oracle whose ideal side is the EH group target
  `ehModexpGroupTarget`.

  This is the AtMul (hbits-free) analogue of `EHWindowInPlaceFoldAt` (Rounds 67 + 68).  It is rebuilt on the
  AtMul one-pass `pmDist` bound `ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R` and the variable
  arithmetic `mulResidueV` / `targetResidueAtMul`.  No new one-pass infrastructure; no QFT; no resource
  counting.  Crucially, there is NO `numWin * wM = bits` multiplication-window exactness assumption ANYWHERE:
  the mul-windowing is INTERNAL to each `ehWindowInPlaceReducedAtMul`, and its error mass is
  `2·mulNumWin bits wMmax / 2^cm` (NOT `numWin`).

  Landed (all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
   • [A/Round 67] `ehWindowInPlaceReducedFoldAtMul` (literal `List.foldl` gate) + `_succ` + `_wellTyped` +
     `_uc_eval_succ`; `targetResidueAtMul_mulResidueV_step`, `foldIdealStateAtMul`, `foldIdealStateAtMul_onePass`;
     the t-pass telescope `ehWindowInPlaceReducedFoldAtMul_pmDist_le` on the LITERAL folded gate
     `≤ t·sqrt(4·((∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)))`.
   • [B/Round 68] the TWO-BASE variable-width specialization: `cFlatV`/`cFlatV_normSq_sum` (reused),
     `ehTwoBaseWindowedInPlaceReducedFoldAtMul` (fold over `concatWidths wY wX nY` + `mixedScheduleV`),
     `twoBaseFoldIdealTargetStateAtMul`, `foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget` (ideal fold state
     IS the EH target `ehModexpGroupTarget`), and `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le` —
     the two-base pmDist bound on the literal hbits-free gate
     `≤ (nY+nX)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·mulNumWin/2^cm)))`, ideal side `ehModexpGroupTarget`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFoldAt
import FormalRV.Shor.WindowedModNShor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.Approx (pmDist pmDist_triangle)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (gate_uc_eval_pmDist_invariant)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (windowV prefixW mulResidueV concatWidths
  mixedScheduleV mixedInvScheduleV mixedScheduleV_pairing mulResidueV_mixedSchedule_eq_twoBaseTarget
  prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulWidths mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV cFlatV_normSq_sum mulResidueV_lt)

/-! ### Deliverable A — the literal folded gate. -/

/-- **★ The HBITS-FREE variable-width multiplicative fold gate.**  A LITERAL left-fold of the new gate
    `ehWindowInPlaceReducedAtMul` over exponent windows `k = 0 … t-1`, each pass at base `gSchedule k` /
    inverse `ginvSchedule k`, local width `w k`, offset `prefixW w k`.  The multiplication-windowing is
    INTERNAL to each pass; no `numWin` argument here. -/
noncomputable def ehWindowInPlaceReducedFoldAtMul (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) : Gate :=
  (List.range t).foldl
    (fun G k => Gate.seq G
      (ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k))
    Gate.I

/-- **★ The fold unfolding step.** -/
theorem ehWindowInPlaceReducedFoldAtMul_succ (wEmax wMmax bits N t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) :
    ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N (t + 1) w gSchedule ginvSchedule
      = Gate.seq (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule)
          (ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule t) (ginvSchedule t) N w t) := by
  unfold ehWindowInPlaceReducedFoldAtMul
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **★ The fold is well-typed** (per-window `ehWindowInPlaceReducedAtMul_wellTyped` via
    `wellTyped_foldl_seq_range`), given every window fits: `w k ≤ wEmax` and `prefixW w k + w k ≤ Le`
    for `k < t`.  NO `hbits`. -/
theorem ehWindowInPlaceReducedFoldAtMul_wellTyped (wEmax wMmax bits N Le t dim : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hwMmaxPos : 0 < wMmax)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hdim : expTopIdxVMul wEmax wMmax bits Le ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold ehWindowInPlaceReducedFoldAtMul
  exact FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range _ t dim
    (by unfold expTopIdxVMul at hdim; omega)
    (fun k hk => ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax bits (gSchedule k) (ginvSchedule k) N Le
      dim w k hwEM hb1 (hwk k hk) (hkfit k hk) hwMmaxPos
      (by unfold expTopIdxVMul at hdim; rw [hspan]; omega))

/-! ### Deliverable C — the `uc_eval` fold step. -/

/-- **★ The `uc_eval` unfolding step** (right-to-left `Gate.seq` orientation). -/
theorem ehWindowInPlaceReducedFoldAtMul_uc_eval_succ (wEmax wMmax bits N t dim : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (s : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    uc_eval (Gate.toUCom dim
        (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N (t + 1) w gSchedule ginvSchedule)) * s
      = uc_eval (Gate.toUCom dim
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule t) (ginvSchedule t) N w t))
          * (uc_eval (Gate.toUCom dim
              (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule)) * s) := by
  rw [ehWindowInPlaceReducedFoldAtMul_succ]
  simp only [Gate.toUCom, uc_eval_seq]
  rw [Matrix.mul_assoc]

/-! ### Deliverable B — the ideal residue trajectory. -/

/-- **★ The per-window forward-multiply step realises the `mulResidueV` recurrence** (pure `Nat.mul_comm`). -/
theorem targetResidueAtMul_mulResidueV_step (N : Nat) (w gSchedule : ℕ → ℕ) (e k : Nat) :
    targetResidueAtMul (gSchedule k) N w e k (mulResidueV w gSchedule N e k)
      = mulResidueV w gSchedule N e (k + 1) := by
  unfold targetResidueAtMul
  show (gSchedule k) ^ windowV w e k * mulResidueV w gSchedule N e k % N
      = (mulResidueV w gSchedule N e k * (gSchedule k) ^ windowV w e k) % N
  rw [Nat.mul_comm]

/-- **★ The ideal state after `t` passes** — the exponent superposition whose per-branch multiplicand
    residue is `mulResidueV … t`. -/
noncomputable def foldIdealStateAtMul (wEmax wMmax bits Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (t : Nat) : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ :=
  cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm (fun e => mulResidueV w gSchedule N e t) c

/-- **★ The one-step ideal advance** — ONE ideal pass at window `k` on the `k`-th ideal state is the
    `(k+1)`-th ideal state (via `targetResidueAtMul_mulResidueV_step`). -/
theorem foldIdealStateAtMul_onePass (wEmax wMmax bits Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (k : Nat) :
    cosetBandStateTwoIdealSuperRAtMul wEmax wMmax bits Le N cm (gSchedule k) w k
        (fun e => mulResidueV w gSchedule N e k) c
      = foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c (k + 1) := by
  unfold foldIdealStateAtMul cosetBandStateTwoIdealSuperRAtMul cosetBandStateTwoExpSuperRAtMul
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [targetResidueAtMul_mulResidueV_step]

/-! ### Deliverable D — the t-pass pmDist telescope on the literal folded gate. -/

/-- **★★★ Round 67 AtMul HEADLINE — the t-PASS deviation bound on the LITERAL hbits-free folded gate.**
    Running the `t`-window fold on the initial ideal state deviates from the `t`-th ideal residue state by
    at most `t·sqrt(4·((∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)))`.  Induction composing the AtMul one-pass `pmDist`
    bound via `pmDist_triangle` + the gate isometry `gate_uc_eval_pmDist_invariant`, advancing the ideal
    trajectory by `foldIdealStateAtMul_onePass`.  The literal `uc_eval (Gate.toUCom …
    ehWindowInPlaceReducedFoldAtMul)` appears on the LHS.  NO `hbits`. -/
theorem ehWindowInPlaceReducedFoldAtMul_pmDist_le (wEmax wMmax bits N Le cm : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ) (t : Nat)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : Le ≤ expTopIdxVMul wEmax wMmax bits Le) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule))
          * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0)
        (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c t)
      ≤ (t : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
  suffices H : ∀ s, (∀ k, k < s → w k ≤ wEmax) → (∀ k, k < s → prefixW w k + w k ≤ Le) →
      pmDist
          (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
              (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N s w gSchedule ginvSchedule))
            * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c 0)
          (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c s)
        ≤ (s : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) from H t hwk hkfit
  intro s
  induction s with
  | zero =>
    intro _ _
    simp only [Nat.cast_zero, zero_mul]
    rw [show ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N 0 w gSchedule ginvSchedule = Gate.I from rfl,
      Gate.toUCom_I, uc_eval_ID_eq_one (by unfold expTopIdxVMul; omega), Matrix.one_mul]
    unfold pmDist; simp
  | succ s ih =>
    intro hwk hkfit
    have IH := ih (fun k hk => hwk k (Nat.lt_succ_of_lt hk)) (fun k hk => hkfit k (Nat.lt_succ_of_lt hk))
    rw [ehWindowInPlaceReducedFoldAtMul_uc_eval_succ]
    refine le_trans (pmDist_triangle _
      (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule s) (ginvSchedule s) N w s))
        * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c s) _) ?_
    rw [gate_uc_eval_pmDist_invariant
      (ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule s) (ginvSchedule s) N w s)
      (expTopIdxVMul wEmax wMmax bits Le)
      (ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax bits (gSchedule s) (ginvSchedule s) N Le
        (expTopIdxVMul wEmax wMmax bits Le) w s hwEM hb1 (hwk s (Nat.lt_succ_self s))
        (hkfit s (Nat.lt_succ_self s)) hwMmax
        (by have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
            rw [expTopIdxVMul, hspan]))]
    have hsecond : pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule s) (ginvSchedule s) N w s))
          * foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c s)
        (foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c (s + 1))
      ≤ Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
      rw [← foldIdealStateAtMul_onePass wEmax wMmax bits Le N cm w gSchedule c s]
      exact ehWindowInPlaceReducedAtMul_onePass_twoCoset_pmDist_le_R wEmax wMmax bits (gSchedule s)
        (ginvSchedule s) N Le cm w s (fun e => mulResidueV w gSchedule N e s) c hwMmax
        (hwk s (Nat.lt_succ_self s)) (hkfit s (Nat.lt_succ_self s)) hwEM hb1 hN hnw
        (fun e => mulResidueV_lt w gSchedule N e s hN1) (hpair s) hbudget hle
    have hcast : ((s : ℝ) + 1)
        * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
      = (s : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
        + Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by ring
    push_cast
    linarith [IH, hsecond, hcast]

/-! ### Deliverable B — the TWO-BASE variable-width specialization (concatenated widths, EH target). -/

/-- **★ The literal TWO-BASE variable-width hbits-free folded gate**: the fold over `nY+nX` windows of the
    concatenated width schedule `concatWidths wY wX nY`, with the mixed base schedule (`y_inv` on the low
    `nY` windows, `g` on the high `nX`). -/
noncomputable def ehTwoBaseWindowedInPlaceReducedFoldAtMul (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) : Gate :=
  ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- **★ The two-base EH-target ideal state**: the exponent superposition whose per-branch multiplicand
    residue IS the EH group target `ehModexpGroupTarget g y_inv N x y`, indexed by `(x, y)` (branch
    `x·2^LY + y`), on the actual variable-width `cosetBandStateTwoAtMul`. -/
noncomputable def twoBaseFoldIdealTargetStateAtMul (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
    c x y • cosetBandStateTwoAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm 0
      (ehModexpGroupTarget g y_inv N x y) (x * 2 ^ prefixW wY nY + y)

/-- **★★ The `nY+nX`-pass ideal fold state IS the two-base EH target state.**  The key semantic weld:
    `mulResidueV_mixedSchedule_eq_twoBaseTarget` (residue) + the `cFlatV` reindex (coefficients). -/
theorem foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) (hnX : 0 < nX) :
    foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
      = twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c := by
  have hM2 : 0 < 2 ^ prefixW wY nY := Nat.two_pow_pos _
  unfold foldIdealStateAtMul cosetBandStateTwoExpSuperRAtMul twoBaseFoldIdealTargetStateAtMul
  rw [show (2 : ℕ) ^ (prefixW wY nY + prefixW wX nX) = 2 ^ prefixW wX nX * 2 ^ prefixW wY nY from by
        rw [← pow_add]; congr 1; omega,
      ← Finset.sum_product']
  refine Finset.sum_nbij' (fun e => (e / 2 ^ prefixW wY nY, e % 2 ^ prefixW wY nY))
    (fun p => p.1 * 2 ^ prefixW wY nY + p.2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_range] at he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ hM2⟩
    rw [Nat.mul_comm] at he; exact Nat.div_lt_of_lt_mul he
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    calc p.1 * 2 ^ prefixW wY nY + p.2
        < p.1 * 2 ^ prefixW wY nY + 2 ^ prefixW wY nY := by omega
      _ = (p.1 + 1) * 2 ^ prefixW wY nY := by ring
      _ ≤ 2 ^ prefixW wX nX * 2 ^ prefixW wY nY := Nat.mul_le_mul_right _ hp.1
  · intro e _
    show (e / 2 ^ prefixW wY nY) * 2 ^ prefixW wY nY + e % 2 ^ prefixW wY nY = e
    rw [Nat.mul_comm]; exact Nat.div_add_mod e (2 ^ prefixW wY nY)
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : (p.1 * 2 ^ prefixW wY nY + p.2) / 2 ^ prefixW wY nY = p.1 := by
      rw [Nat.mul_comm p.1 (2 ^ prefixW wY nY), Nat.mul_add_div hM2, Nat.div_eq_of_lt hp.2, Nat.add_zero]
    have h2 : (p.1 * 2 ^ prefixW wY nY + p.2) % 2 ^ prefixW wY nY = p.2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    show ((p.1 * 2 ^ prefixW wY nY + p.2) / 2 ^ prefixW wY nY,
      (p.1 * 2 ^ prefixW wY nY + p.2) % 2 ^ prefixW wY nY) = p
    exact Prod.ext h1 h2
  · intro e he
    rw [Finset.mem_range] at he
    have hylt : e % 2 ^ prefixW wY nY < 2 ^ prefixW wY nY := Nat.mod_lt _ hM2
    have hxlt : e / 2 ^ prefixW wY nY < 2 ^ prefixW wX nX := by
      rw [Nat.mul_comm] at he; exact Nat.div_lt_of_lt_mul he
    have hde : (e / 2 ^ prefixW wY nY) * 2 ^ prefixW wY nY + e % 2 ^ prefixW wY nY = e := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod e (2 ^ prefixW wY nY)
    have hmul : mulResidueV (concatWidths wY wX nY)
          (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) N e (nY + nX)
        = ehModexpGroupTarget g y_inv N (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY) := by
      have hkey := mulResidueV_mixedSchedule_eq_twoBaseTarget wY wX nX nY g y_inv N
        (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY) hN hnX hylt hxlt
      rwa [hde] at hkey
    show cFlatV wY nY c e
          • cosetBandStateTwoAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm 0
          (mulResidueV (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) N e (nY + nX)) e
        = c (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY)
          • cosetBandStateTwoAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm 0
              (ehModexpGroupTarget g y_inv N (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY))
              ((e / 2 ^ prefixW wY nY) * 2 ^ prefixW wY nY + e % 2 ^ prefixW wY nY)
    unfold cFlatV
    rw [hmul, hde]

/-- **★★★ Round 68 AtMul HEADLINE — the TWO-BASE variable-width `t`-pass `pmDist` bound** on the literal
    `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFoldAtMul …)` state vs. the EH-target ideal state
    `twoBaseFoldIdealTargetStateAtMul` (whose per-branch residue IS `ehModexpGroupTarget g y_inv N x y`):
    `≤ (nY+nX)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·mulNumWin/2^cm)))`.  Instantiates the AtMul t-pass telescope at
    `t = nY+nX`, rewriting the ideal via `foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget` (Deliverable D)
    and the coefficient norm via `cFlatV_normSq_sum` (Deliverable A).  NO `hbits`; error uses `mulNumWin`. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hnw : 0 < mulNumWin bits wMmax) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX)) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
          * foldIdealStateAtMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX) N cm
              (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0)
        (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
            ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
              * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))) := by
  rw [← foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget wEmax wMmax bits wY wX nX nY N cm g y_inv c hN hnX,
    ← cFlatV_normSq_sum wY wX nX nY c]
  exact ehWindowInPlaceReducedFoldAtMul_pmDist_le wEmax wMmax bits N (prefixW wY nY + prefixW wX nX) cm
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
    hwMmax hwEM hb1 hN hnw hN1 hwC
    (fun k hk => by
      rw [← prefixW_succ (concatWidths wY wX nY) k]
      calc prefixW (concatWidths wY wX nY) (k + 1)
          ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
        _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
    (fun k => mixedScheduleV_pairing g ginv y_inv y_inv_inv (concatWidths wY wX nY) nY N hgg hyi k)
    hbudget hle

/-! ### Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_uc_eval_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.targetResidueAtMul_mulResidueV_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.foldIdealStateAtMul_onePass
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehWindowInPlaceReducedFoldAtMul_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le

end FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
