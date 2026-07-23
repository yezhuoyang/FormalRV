/-
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone — THE CONCRETE TIGHT pmDist BOUND on the
  REAL folded gate, modulo `FoldFramePreserved` ALONE.
  ════════════════════════════════════════════════════════════════════════════════════════════════════

  This is the ASSEMBLE of the FoldTightAgreeOff programme.  The abstract engine
  `EHFoldHybridAgreeOff.foldTight_pmDist_le_of_framePreserved` produces the TIGHT (√-of-SUM) bound
    `pmDist (physFold perms t (ideal 0)) (ideal t) ≤ √(4·(t·cε))`
  modulo FOUR obligations.  Three are now DISCHARGED at the concrete GE2021 multiplicative fold gate
  `ehWindowInPlaceReducedFoldAtMul`:
    • `hstep`        := `EHFoldTightConcreteHstep.concrete_hstep`   (per-pass AGREE-OFF, PROVEN),
    • `hnorm_ideal`  := `EHFoldTightConcrete.concreteIdeal_norm_invariant`  (ideal-norm residue-invariance,
                        PROVEN),
    • `hpp`          := `EHFoldTightConcreteHpp.concrete_hpp`        (per-pass IDEAL wrap mass ≤ cε, PROVEN).
  The FOURTH — `EHFoldHybridAgreeOff.FoldFramePreserved` (gidney2019 Thm 2.13's frame-preservation) — is
  the ONE paper-faithful obligation GE2021 delegates; it is carried here as an EXPLICIT hypothesis
  `hframe`, with NO free instance fabricated.

  Then `EHFoldTightConcrete.uc_eval_fold_eq_physFold` rewrites the abstract `physFold` back to the literal
  physical `uc_eval (Gate.toUCom … ehWindowInPlaceReducedFoldAtMul …)` acting on `concreteIdeal 0`.

  §1 FOLD-LEVEL HEADLINE `ehWindowInPlaceReducedFoldAtMul_pmDist_le_tight` (general `t`, `w`, `gSchedule`):
    pmDist (uc_eval(fold_t)·concreteIdeal 0) (concreteIdeal t) ≤ √(4·(t·concreteCε))
  = the TIGHT √-of-sum bound on the REAL FOLD gate, gated ONLY on `FoldFramePreserved`.

  §2 TWO-BASE HEADLINE `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight` (the CORRECTNESS object,
  :212) — LIFTED from §1 by `t := nY+nX`, `w := concatWidths`, mixed base schedule, endpoint rewritten to
  `twoBaseFoldIdealTargetStateAtMul` (EH-target) exactly as the loose bound `…_pmDist_le` (:296) does:
    pmDist (uc_eval(ehTwoBaseWindowedInPlaceReducedFoldAtMul …)·concreteIdeal 0) (twoBaseFoldIdealTargetStateAtMul …)
      ≤ √(4·((nY+nX)·((∑ₓ∑ᵧ‖c x y‖²)·(2·mulNumWin/2^cm)))).
  Contrast with the LOOSE per-pass triangle `…_pmDist_le` (a SUM of √, `(nY+nX)·√(…)`), unconditional but too
  weak to clear GE2021's `hdev` at `cm ≈ 43.6`.  This TIGHT √-of-sum form is exactly what
  `EHResourceSeparatingMass.hdev_tight_ge2021_clears_param` consumes (numeric bridge in
  `EHFoldTightConcreteHdev`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcrete
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteHstep
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcreteHpp
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldHybridAgreeOff
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.Approx (pmDist)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
open FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete
open FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff (physFold FoldFramePreserved
  foldTight_pmDist_le_of_framePreserved)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul twoBaseFoldIdealTargetStateAtMul
   foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (concatWidths mixedScheduleV mixedInvScheduleV mixedScheduleV_pairing prefixW_concat_high
   prefixW_mono prefixW_succ)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV cFlatV_normSq_sum)

section Capstone

variable (wEmax wMmax bits N Le cm : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)

/-- **★★★ THE CONCRETE TIGHT pmDist BOUND on the REAL FOLD gate `ehWindowInPlaceReducedFoldAtMul`,
    modulo `FoldFramePreserved` ALONE.**  (FOLD-level — general `t`, `w`, `gSchedule`; the TWO-BASE
    correctness-object bound `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight` is LIFTED from
    this below.)

    Running the literal `t`-window multiplicative fold `ehWindowInPlaceReducedFoldAtMul` on the initial
    ideal exp-superposition `concreteIdeal 0` deviates from the `t`-th ideal residue state
    `concreteIdeal t` by at most the TIGHT √-of-SUM amount `√(4·(t·concreteCε))` — a SINGLE deviation
    application, NOT the loose per-pass triangle `t·√(…)`.

    All of the engine's discharged obligations are the GENUINE concrete glue:
      `hstep`       = `concrete_hstep` (per-pass agree-off off the full wrap union),
      `hnorm_ideal` = `concreteIdeal_norm_invariant` (ideal total Born weight residue-independent),
      `hpp`         = `concrete_hpp` (per-pass ideal wrap mass ≤ `concreteCε`).
    The ONLY carried obligation is `hframe : FoldFramePreserved …` — gidney2019 Thm 2.13's
    frame-preservation, the assumption GE2021 delegates.  The `physFold` of the engine is rewritten to the
    literal physical `uc_eval (Gate.toUCom … ehWindowInPlaceReducedFoldAtMul …)` via
    `uc_eval_fold_eq_physFold`. -/
theorem ehWindowInPlaceReducedFoldAtMul_pmDist_le_tight (t : Nat)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hN1 : 1 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hframe : FoldFramePreserved
      (concretePerms wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax)
      (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c)
      (fun _ => concreteBad wEmax wMmax bits N Le cm) t) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule))
          * concreteIdeal wEmax wMmax bits N Le cm w gSchedule c 0)
        (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c t)
      ≤ Real.sqrt (4 * ((t : ℝ) * concreteCε wMmax bits Le cm c)) := by
  -- feed the engine the three discharged obligations + the carried frame-preservation
  have hengine := foldTight_pmDist_le_of_framePreserved
    (concretePerms wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax)
    (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c)
    (fun _ => concreteBad wEmax wMmax bits N Le cm) t (concreteCε wMmax bits Le cm c)
    (EHFoldTightConcreteHstep.concrete_hstep wEmax wMmax bits N Le cm w gSchedule ginvSchedule c t
      hwMmax hwEM hb1 hN hN1 hnw hwk hkfit hpair hbudget)
    (concreteIdeal_norm_invariant wEmax wMmax bits N Le cm w gSchedule c t hN hN1 hbudget)
    hframe
    (fun k hk => EHFoldTightConcreteHpp.concrete_hpp wEmax wMmax bits N Le cm w gSchedule c t hN hN1 hnw
      hbudget k hk)
  -- rewrite the abstract `physFold` back to the literal physical `uc_eval` of the folded gate
  rw [uc_eval_fold_eq_physFold wEmax wMmax bits N Le cm w gSchedule ginvSchedule c hwEM hb1 hwMmax t
    hwk hkfit]
  exact hengine

end Capstone

/-! ## §2. The fold→TWO-BASE LIFT — the GENUINE tight bound on the CORRECTNESS object.

  `ehTwoBaseWindowedInPlaceReducedFoldAtMul` (EHMulFoldTwoBase:212) IS `ehWindowInPlaceReducedFoldAtMul`
  at `t := nY+nX`, `w := concatWidths wY wX nY`, `gSchedule := mixedScheduleV g y_inv …`,
  `ginvSchedule := mixedInvScheduleV ginv y_inv_inv …`.  MIRRORING the loose bound's lift
  (`EHMulFoldTwoBase.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le`, :296), we instantiate the
  fold-level tight bound at that schedule and rewrite the ideal endpoint to the EH-target state
  `twoBaseFoldIdealTargetStateAtMul` via `foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget`, and the
  coefficient norm via `cFlatV_normSq_sum`. -/

section TwoBase

variable (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
  (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)

/-- **★★★ THE GENUINE TWO-BASE TIGHT pmDist BOUND on the CORRECTNESS object
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul`, modulo `FoldFramePreserved` ALONE.**

    The literal `nY+nX`-window two-base fold (the object the correctness capstone uses) deviates from the
    EH-target ideal state `twoBaseFoldIdealTargetStateAtMul` (per-branch residue `= ehModexpGroupTarget
    g y_inv N x y`) by at most the TIGHT √-of-SUM amount
    `√(4·((nY+nX)·((∑ₓ∑ᵧ‖c x y‖²)·(2·mulNumWin/2^cm))))` — `√(nY+nX)`× tighter than the loose per-pass
    triangle `(nY+nX)·√(…)`.  This is exactly the shape `EHResourceSeparatingMass.hdev_tight_ge2021_clears`
    consumes at GE2021's exact `cm ≈ 43.6`.  Same lift as the loose bound (:296); the ONLY carried
    obligation is `hframe : FoldFramePreserved` (gidney2019 Thm 2.13, no free instance). -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hN1 : 1 < N) (hnw : 0 < mulNumWin bits wMmax) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits)
    (hframe : FoldFramePreserved
      (concretePerms wEmax wMmax bits N (prefixW wY nY + prefixW wX nX)
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
        (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) hwEM hb1 hwMmax)
      (concreteIdeal wEmax wMmax bits N (prefixW wY nY + prefixW wX nX) cm
        (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c))
      (fun _ => concreteBad wEmax wMmax bits N (prefixW wY nY + prefixW wX nX) cm) (nY + nX)) :
    pmDist
        (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
            (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv))
          * concreteIdeal wEmax wMmax bits N (prefixW wY nY + prefixW wX nX) cm
              (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) 0)
        (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY N cm g y_inv c)
      ≤ Real.sqrt (4 * (↑(nY + nX) * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))) := by
  -- endpoint: EH-target = the (nY+nX)-th ideal fold state
  rw [← foldIdealStateAtMul_mixedSchedule_eq_twoBaseTarget wEmax wMmax bits wY wX nX nY N cm g y_inv c hN hnX]
  -- coefficient norm: ∑ₓ∑ᵧ‖c x y‖² = ∑ₑ‖cFlatV wY nY c e‖²
  rw [← cFlatV_normSq_sum wY wX nX nY c]
  -- instantiate the FOLD-level tight bound at the two-base schedule (same hyps the loose bound discharges)
  have hlift := ehWindowInPlaceReducedFoldAtMul_pmDist_le_tight wEmax wMmax bits N
    (prefixW wY nY + prefixW wX nX) cm (concatWidths wY wX nY)
    (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
    (mixedInvScheduleV ginv y_inv_inv (concatWidths wY wX nY) nY) (cFlatV wY nY c) (nY + nX)
    hwMmax hwEM hb1 hN hN1 hnw hwC
    (fun k _ => by
      rw [← prefixW_succ (concatWidths wY wX nY) k]
      calc prefixW (concatWidths wY wX nY) (k + 1)
          ≤ prefixW (concatWidths wY wX nY) (nY + nX) := prefixW_mono (concatWidths wY wX nY) (by omega)
        _ = prefixW wY nY + prefixW wX nX := prefixW_concat_high wY wX nY nX)
    (fun k => mixedScheduleV_pairing g ginv y_inv y_inv_inv (concatWidths wY wX nY) nY N hgg hyi k)
    hbudget hframe
  -- the fold object at this schedule IS ehTwoBaseWindowedInPlaceReducedFoldAtMul (def), and concreteCε
  -- unfolds to `(∑ₑ‖cFlatV‖²)·(2·mulNumWin/2^cm)` — so `hlift` closes the goal up to these defeqs.
  simpa only [ehTwoBaseWindowedInPlaceReducedFoldAtMul, concreteCε] using hlift

end TwoBase

/-! ## Verification. -/

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone.ehWindowInPlaceReducedFoldAtMul_pmDist_le_tight
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight

/-! ## Wiring note — the TWO-BASE tight bound is what clears GE2021's `hdev` at `cm ≈ 43.6`.

  `ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight` is on the CORRECTNESS object (:212) with the
  EH-target endpoint `twoBaseFoldIdealTargetStateAtMul`.  Its TIGHT `√(4·((nY+nX)·(∑‖c‖²)·(2·mulNumWin/2^cm)))`
  form (√ of the SUM) is exactly what `EHResourceSeparatingMass.hdev_tight_ge2021_clears_param` consumes to
  clear the separating-mass `hdev` at GE2021's exact `cm ≈ 43.6` (the LOOSE `(nY+nX)·√(…)` is too weak) —
  the DERIVED numeric bridge is `EHFoldTightConcreteHdev.ehTwoBase_tight_dev_clears_hdev_ge2021`. -/
#check @FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone.ehTwoBaseWindowedInPlaceReducedFoldAtMul_pmDist_le_tight

end FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteCapstone
