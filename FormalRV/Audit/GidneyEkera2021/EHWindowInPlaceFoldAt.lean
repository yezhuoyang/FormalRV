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

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt
import FormalRV.Shor.WindowedModNShor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.Approx (pmDist pmDist_triangle)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist (gate_uc_eval_pmDist_invariant)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceReducedAt (ehWindowInPlaceReducedAt
  ehWindowInPlaceReducedAt_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (windowV prefixW mulResidueV)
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
    (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N)
    (hwk : ∀ k, w k ≤ wEmax) (hkfit : ∀ k, prefixW w k + w k ≤ Le)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : Le ≤ expTopIdxV wEmax wM bits numWin Le) (t : Nat) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
            (ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le t w gSchedule ginvSchedule))
          * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c 0)
        (foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c t)
      ≤ (t : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    rw [show ehWindowInPlaceReducedFoldAt wEmax wM bits N numWin Le 0 w gSchedule ginvSchedule = Gate.I from rfl,
      Gate.toUCom_I, uc_eval_ID_eq_one (by unfold expTopIdxV; omega), Matrix.one_mul]
    unfold pmDist; simp
  | succ t ih =>
    rw [ehWindowInPlaceReducedFoldAt_uc_eval_succ]
    refine le_trans (pmDist_triangle _
      (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
          (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule t) (ginvSchedule t) N numWin w t))
        * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c t) _) ?_
    rw [gate_uc_eval_pmDist_invariant
      (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule t) (ginvSchedule t) N numWin w t)
      (expTopIdxV wEmax wM bits numWin Le)
      (ehWindowInPlaceReducedAt_wellTyped wEmax wM bits (gSchedule t) (ginvSchedule t) N numWin Le
        (expTopIdxV wEmax wM bits numWin Le) w t hwEM hb1 (hwk t) (hkfit t) hbits (le_of_eq rfl))]
    have hsecond : pmDist
        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin Le)
            (ehWindowInPlaceReducedAt wEmax wM bits (gSchedule t) (ginvSchedule t) N numWin w t))
          * foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c t)
        (foldIdealStateAt wEmax wM bits numWin Le N cm w gSchedule c (t + 1))
      ≤ Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
          * (2 * (numWin : ℝ) / 2 ^ cm))) := by
      rw [← foldIdealStateAt_onePass wEmax wM bits numWin Le N cm w gSchedule c t]
      exact ehWindowInPlaceReducedAt_onePass_twoCoset_pmDist_le_R wEmax wM bits (gSchedule t) (ginvSchedule t)
        N numWin Le cm w t (fun e => mulResidueV w gSchedule N e t) c hwM (hwk t) (hkfit t) hwEM hb1 hbits hN hnw
        (fun e => mulResidueV_lt w gSchedule N e t hN1) (hpair t) hbudget hle
    have hcast : ((t : ℝ) + 1)
        * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) * (2 * (numWin : ℝ) / 2 ^ cm)))
      = (t : ℝ) * Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm)))
        + Real.sqrt (4 * ((∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e))
            * (2 * (numWin : ℝ) / 2 ^ cm))) := by ring
    push_cast
    linarith [ih, hsecond, hcast]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_wellTyped
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_uc_eval_succ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.targetResidueAt_mulResidueV_step
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.foldIdealStateAt_onePass
#verify_clean FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt.ehWindowInPlaceReducedFoldAt_pmDist_le

end FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt
