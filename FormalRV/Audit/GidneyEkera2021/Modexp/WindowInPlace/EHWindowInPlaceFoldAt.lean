/-
  FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt — Round 67: the VARIABLE-WIDTH (partial-window)
  multiplicative fold of `ehWindowInPlaceReducedAt` across exponent windows, and its `pmDist` telescope.

  The direct partial-window analogue of `EHWindowInPlaceFold` (the fold + ideal trajectory) + the pmDist
  part of `EHTwoBaseFoldPmDist` (the t-pass telescope), rebuilt on the Round-66 one-pass pmDist bound
  `ehWindowInPlaceReducedAt_onePass_twoCoset_pmDist_le_R` and the variable arithmetic `mulResidueV` /
  `targetResidueAt`.  No new one-pass infrastructure; no QFT; no resource counting.  `numWin * wM = bits`
  remains the multiplication-window exactness assumption.

  Landed (all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
   • [A] `ehWindowInPlaceReducedFoldAt` (literal `List.foldl` gate) + `_succ` + `_wellTyped`.
   • [B] `targetResidueAt_mulResidueV_step`, `mulResidueV_lt`, `foldIdealStateAt`, `foldIdealStateAt_onePass`.
   • [C] `ehWindowInPlaceReducedFoldAt_uc_eval_succ`.
   • [D] `ehWindowInPlaceReducedFoldAt_pmDist_le` — the t-pass deviation bound on the LITERAL folded gate
     `≤ t·sqrt(4·((∑ₑ‖c e‖²)·(2·numWin/2^cm)))`, via `pmDist_triangle` + `gate_uc_eval_pmDist_invariant` +
     the Round-66 one-pass bound + `foldIdealStateAt_onePass`.
   • [Round 68] the TWO-BASE variable-width specialization: `cFlatV` + `cFlatV_normSq_sum`,
     `ehTwoBaseWindowedInPlaceReducedFoldAt` (fold over `concatWidths wY wX nY` + `mixedScheduleV`),
     `twoBaseFoldIdealTargetStateAt`, `foldIdealStateAt_mixedSchedule_eq_twoBaseTarget` (ideal fold state IS the
     EH target `ehModexpGroupTarget`, via `mulResidueV_mixedSchedule_eq_twoBaseTarget` + the `cFlatV` reindex),
     and `ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le` — the two-base pmDist bound on the literal gate
     `≤ (nY+nX)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))`, ideal side `ehModexpGroupTarget`.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceTwoCosetAt
import FormalRV.Shor.WindowedModNShor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.Approx (pmDist pmDist_triangle)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (gate_uc_eval_pmDist_invariant)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt (ehWindowInPlaceReducedAt
  ehWindowInPlaceReducedAt_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (windowV prefixW mulResidueV concatWidths
  mixedScheduleV mixedInvScheduleV mixedScheduleV_pairing mulResidueV_mixedSchedule_eq_twoBaseTarget
  prefixW_succ prefixW_mono prefixW_concat_high)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt

/-! ### Deliverable A — the literal folded gate. -/

/-- **★ The variable-width multiplicative fold gate.**  A LITERAL left-fold of `ehWindowInPlaceReducedAt`
    over exponent windows `k = 0 … t-1`, each pass at base `gSchedule k` / inverse `ginvSchedule k`, local
    width `w k`, offset `prefixW w k`.  No recursive shadow state — the syntactic `Gate` is right here. -/
noncomputable def ehWindowInPlaceReducedFoldAt (wEmax wM bits N numWin Le t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) : Gate :=
  (List.range t).foldl
    (fun G k => Gate.seq G
      (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule k) (ginvSchedule k) N numWin w k))
    Gate.I

/-- **★ The fold unfolding step.** -/
theorem ehWindowInPlaceReducedFoldAt_succ (wEmax wM bits N numWin Le t : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) :
    ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le (t + 1) w gSchedule ginvSchedule
      = Gate.seq (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le t w gSchedule ginvSchedule)
          (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule t) (ginvSchedule t) N numWin w t) := by
  unfold ehWindowInPlaceReducedFoldAt
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **★ The fold is well-typed** (per-window `ehWindowInPlaceReducedAt_wellTyped` via `wellTyped_foldl_seq_range`),
    given every window fits: `w k ≤ wEmax` and `prefixW w k + w k ≤ Le` for `k < t`. -/
theorem ehWindowInPlaceReducedFoldAt_wellTyped (wEmax wM bits N numWin Le t dim : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hdim : expTopIdxV wEmax wM bits numWin Le ≤ dim) :
    Gate.WellTyped dim (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le t w gSchedule ginvSchedule) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  unfold ehWindowInPlaceReducedFoldAt
  exact FormalRV.BQAlgo.WindowedModNShor.wellTyped_foldl_seq_range _ t dim
    (by unfold expTopIdxV at hdim; omega)
    (fun k hk => ehWindowInPlaceReducedAt_wellTyped wEmax wM bits (gSchedule k) (ginvSchedule k) N numWin Le
      dim w k hwEM hb1 (hwk k hk) (hkfit k hk) hbits (by unfold expTopIdxV at hdim; omega))

/-! ### Deliverable C — the `uc_eval` fold step. -/

/-- **★ The `uc_eval` unfolding step** (right-to-left `Gate.seq` orientation): applying `fold (t+1)` is
    applying `fold t` then the `t`-th pass. -/
theorem ehWindowInPlaceReducedFoldAt_uc_eval_succ (wEmax wM bits N numWin Le t dim : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (s : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    uc_eval (Gate.toUCom dim
        (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le (t + 1) w gSchedule ginvSchedule)) * s
      = uc_eval (Gate.toUCom dim
            (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule t) (ginvSchedule t) N numWin w t))
          * (uc_eval (Gate.toUCom dim
              (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le t w gSchedule ginvSchedule)) * s) := by
  rw [ehWindowInPlaceReducedFoldAt_succ]
  simp only [Gate.toUCom, uc_eval_seq]
  rw [Matrix.mul_assoc]

/-! ### Deliverable B — the ideal residue trajectory. -/

/-- **★ The per-window forward-multiply step realises the `mulResidueV` recurrence** (pure `Nat.mul_comm`). -/
theorem targetResidueAt_mulResidueV_step (N : Nat) (w gSchedule : ℕ → ℕ) (e k : Nat) :
    targetResidueAt (gSchedule k) N w e k (mulResidueV w gSchedule N e k)
      = mulResidueV w gSchedule N e (k + 1) := by
  unfold targetResidueAt
  show (gSchedule k) ^ windowV w e k * mulResidueV w gSchedule N e k % N
      = (mulResidueV w gSchedule N e k * (gSchedule k) ^ windowV w e k) % N
  rw [Nat.mul_comm]

/-- The multiplicative residue is always `< N` (for `1 < N`). -/
theorem mulResidueV_lt (w gSchedule : ℕ → ℕ) (N e t : Nat) (hN1 : 1 < N) :
    mulResidueV w gSchedule N e t < N := by
  cases t with
  | zero => exact hN1
  | succ k => exact Nat.mod_lt _ (by omega)

/-- **★ The ideal state after `t` passes** — the exponent superposition whose per-branch multiplicand residue
    is `mulResidueV … t`. -/
noncomputable def foldIdealStateAt (wEmax wM bits numWin Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (t : Nat) : Matrix (Fin (2 ^ expTopIdxV wEmax wM bits numWin Le)) (Fin 1) ℂ :=
  cosetBandStateTwoExpSuperRAt wEmax wM bits numWin Le N cm (fun e => mulResidueV w gSchedule N e t) c

/-- **★ The one-step ideal advance** — ONE ideal pass at window `k` on the `k`-th ideal state is the
    `(k+1)`-th ideal state (via the multiplicative recurrence `targetResidueAt_mulResidueV_step`). -/
theorem foldIdealStateAt_onePass (wEmax wM bits numWin Le N cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (k : Nat) :
    cosetBandStateTwoIdealSuperRAt wEmax wM bits numWin Le N cm (gSchedule k) w k
        (fun e => mulResidueV w gSchedule N e k) c
      = foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c (k + 1) := by
  unfold foldIdealStateAt cosetBandStateTwoIdealSuperRAt cosetBandStateTwoExpSuperRAt
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [targetResidueAt_mulResidueV_step]

/-! ### Deliverable D — the t-pass pmDist telescope on the literal folded gate. -/

/-- **★★★ Round 67 HEADLINE — the t-PASS deviation bound on the LITERAL variable-width folded gate.**
    Running the `t`-window fold on the initial ideal state deviates from the `t`-th ideal residue state by at
    most `t·sqrt(4·((∑ₑ‖c e‖²)·(2·numWin/2^cm)))`.  Induction composing the Round-66 one-pass `pmDist` bound
    via `pmDist_triangle` + the gate isometry `gate_uc_eval_pmDist_invariant`, advancing the ideal trajectory by
    `foldIdealStateAt_onePass`.  Unitary-safe (`pmDist`); the literal `uc_eval (Gate.toUCom …
    ehWindowInPlaceReducedFoldAt)` appears on the LHS. -/
theorem ehWindowInPlaceReducedFoldAt_pmDist_le (wEmax wM bits N numWin Le cm : Nat)
    (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ) (t : Nat)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : Le ≤ expTopIdxV wEmax wM bits numWin Le) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
            (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le t w gSchedule ginvSchedule))
          * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c 0)
        (foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c t)
      ≤ (t : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  suffices H : ∀ s, (∀ k, k < s → w k ≤ wEmax) → (∀ k, k < s → prefixW w k + w k ≤ Le) →
      pmDist
          (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
              (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le s w gSchedule ginvSchedule))
            * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c 0)
          (foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c s)
        ≤ (s : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm))) from H t hwk hkfit
  intro s
  induction s with
  | zero =>
    intro _ _
    simp only [Nat.cast_zero, zero_mul]
    rw [show ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le 0 w gSchedule ginvSchedule = Gate.I from rfl,
      Gate.toUCom_I, uc_eval_ID_eq_one (by unfold expTopIdxV; omega), Matrix.one_mul]
    unfold pmDist; simp
  | succ s ih =>
    intro hwk hkfit
    have IH := ih (fun k hk => hwk k (Nat.lt_succ_of_lt hk)) (fun k hk => hkfit k (Nat.lt_succ_of_lt hk))
    rw [ehWindowInPlaceReducedFoldAt_uc_eval_succ]
    refine le_trans (pmDist_triangle _
      (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
          (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule s) (ginvSchedule s) N numWin w s))
        * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c s) _) ?_
    rw [gate_uc_eval_pmDist_invariant
      (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule s) (ginvSchedule s) N numWin w s)
      (expTopIdxV wEmax wM bits numWin Le)
      (ehWindowInPlaceReducedAt_wellTyped wEmax wM bits (gSchedule s) (ginvSchedule s) N numWin Le
        (expTopIdxV wEmax wM bits numWin Le) w s hwEM hb1 (hwk s (Nat.lt_succ_self s))
        (hkfit s (Nat.lt_succ_self s)) hbits (le_of_eq rfl))]
    have hsecond : pmDist
        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
            (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule s) (ginvSchedule s) N numWin w s))
          * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c s)
        (foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c (s + 1))
      ≤ Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
      rw [← foldIdealStateAt_onePass wEmax wM bits numWin Le N cm w gSchedule c s]
      exact ehWindowInPlaceReducedAt_onePass_twoCoset_pmDist_le_R wEmax wM bits (gSchedule s) (ginvSchedule s)
        N numWin Le cm w s (fun e => mulResidueV w gSchedule N e s) c hwM (hwk s (Nat.lt_succ_self s))
        (hkfit s (Nat.lt_succ_self s)) hwEM hb1 hbits hN hnw
        (fun e => mulResidueV_lt w gSchedule N e s hN1) (hpair s) hbudget hle
    have hcast : ((s : ℝ) + 1)
        * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      = (s : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm)))
        + Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm))) := by ring
    push_cast
    linarith [IH, hsecond, hcast]

/-! ### Deliverables A–E — the TWO-BASE variable-width specialization (concatenated widths, EH target). -/

/-- Coefficient flattening for the concatenated variable-width exponent: `e = x·2^LY + y`, `LY = prefixW wY nY`. -/
def cFlatV (wY : ℕ → ℕ) (nY : ℕ) (c : ℕ → ℕ → ℂ) : ℕ → ℂ :=
  fun e => c (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY)

/-- **★ Deliverable A — the flattened norm sum reindexes to the product of the two exponent ranges** (via the
    `(x,y) ↦ x·2^LY + y` bijection). -/
theorem cFlatV_normSq_sum (wY wX : ℕ → ℕ) (nX nY : ℕ) (c : ℕ → ℕ → ℂ) :
    (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)), Complex.normSq (cFlatV wY nY c e))
      = ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
          Complex.normSq (c x y) := by
  have hM2 : 0 < 2 ^ prefixW wY nY := Nat.two_pow_pos _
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
  · intro e _
    rfl

/-- **★ Deliverable B — the literal TWO-BASE variable-width folded gate**: the fold over `nY+nX` windows of the
    concatenated width schedule `concatWidths wY wX nY`, with the mixed base schedule (`y_inv` on the low `nY`
    windows, `g` on the high `nX`). -/
noncomputable def ehTwoBaseWindowedInPlaceReducedFoldAt (wEmax wM bits N numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) : Gate :=
  ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin (prefixW wY nY + prefixW wX nX) (nY + nX)
    (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY)

/-- **★ Deliverable C — the two-base EH-target ideal state**: the exponent superposition whose per-branch
    multiplicand residue IS the EH group target `ehModexpGroupTarget g y_inv N x y`, indexed by `(x, y)`
    (branch `x·2^LY + y`), on the actual variable-width `cosetBandStateTwoAt`. -/
noncomputable def twoBaseFoldIdealTargetStateAt (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) :
    Matrix (Fin (2 ^ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))) (Fin 1) ℂ :=
  ∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
    c x y • cosetBandStateTwoAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm 0
      (ehModexpGroupTarget g y_inv N x y) (x * 2 ^ prefixW wY nY + y)

/-- **★★ Deliverable D — the `nY+nX`-pass ideal fold state IS the two-base EH target state.**  The key semantic
    weld: `mulResidueV_mixedSchedule_eq_twoBaseTarget` (residue) + the `cFlatV` reindex (coefficients). -/
theorem foldIdealStateAt_mixedSchedule_eq_twoBaseTarget (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY N cm g y_inv : Nat) (c : ℕ → ℕ → ℂ) (hN : 0 < N) (hnX : 0 < nX) :
    foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
      = twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c := by
  have hM2 : 0 < 2 ^ prefixW wY nY := Nat.two_pow_pos _
  unfold foldIdealStateAt cosetBandStateTwoExpSuperRAt twoBaseFoldIdealTargetStateAt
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
    show c (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY)
          • cosetBandStateTwoAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm 0
          (mulResidueV (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) N e (nY + nX)) e
        = c (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY)
          • cosetBandStateTwoAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm 0
              (ehModexpGroupTarget g y_inv N (e / 2 ^ prefixW wY nY) (e % 2 ^ prefixW wY nY))
              ((e / 2 ^ prefixW wY nY) * 2 ^ prefixW wY nY + e % 2 ^ prefixW wY nY)
    rw [hmul, hde]

/-- **★★★ Round 68 HEADLINE — the TWO-BASE variable-width `t`-pass `pmDist` bound** on the literal
    `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFoldAt …)` state vs. the EH-target ideal state
    `twoBaseFoldIdealTargetStateAt` (whose per-branch residue IS `ehModexpGroupTarget g y_inv N x y`):
    `≤ (nY+nX)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))`.  Instantiates the Round-67 t-pass telescope at
    `t = nY+nX`, rewriting the ideal via `foldIdealStateAt_mixedSchedule_eq_twoBaseTarget` (Deliverable D) and
    the coefficient norm via `cFlatV_normSq_sum` (Deliverable A). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le (wEmax wM bits N numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX)) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv y_inv y_inv_inv))
          * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
              (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0)
        (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c)
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
            ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  rw [← foldIdealStateAt_mixedSchedule_eq_twoBaseTarget wEmax wM bits numWin wY wX nX nY N cm g y_inv c hN hnX,
    ← cFlatV_normSq_sum wY wX nX nY c]
  exact ehWindowInPlaceReducedFoldAt_pmDist_le wEmax wM bits N numWin (prefixW wY nY + prefixW wX nX) cm
    (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
    hwM hwEM hb1 hbits hN hnw hN1 hwC
    (fun k hk => by
      rw [← prefixW_succ (concatWidths wY wX nY) k]
      calc prefixW (concatWidths wY wX nY) (k + 1)
          ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
        _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
    (fun k => mixedScheduleV_pairing g ginv y_inv y_inv_inv (concatWidths wY wX nY) nY N hgg hyi k)
    hbudget hle

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.cFlatV_normSq_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.foldIdealStateAt_mixedSchedule_eq_twoBaseTarget
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_uc_eval_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.targetResidueAt_mulResidueV_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.foldIdealStateAt_onePass
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_pmDist_le

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt
