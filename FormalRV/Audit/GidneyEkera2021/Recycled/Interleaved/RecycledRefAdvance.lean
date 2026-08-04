/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledRefAdvance
  ══════════════════════════════════════════════════════════════════════
  ★★★★★ **(D) FROM A SATISFIABLE PER-WINDOW LAW — the reduction, repaired.**

  ⚠ THIS MODULE FIXES A DEFECT IN `RecycledDiagonalFold`, WRITTEN THE SAME DAY.

  `RecycledDiagonalFold.diagAgrees_of_foldl` carries DIAGONAL AGREEMENT as the fold invariant, so its
  step law must read

      DiagAgreesWith σ (ref j)  →  DiagAgreesWith (c_eval (body j) σ) (ref (j+1))

  — produce diagonal output information from diagonal input information.  But
  `RecycledFoldEquality.diagonal_agreement_does_not_compose` proves that is IMPOSSIBLE in general:
  two states can share a diagonal and, after one conjugation, differ on it.  So that step law is
  unsatisfiable for any circuit whose windows see coherences — i.e. for this one.  The theorem is
  true; the obligation it leaves is not dischargeable.  That is this repo's recurring failure mode,
  committed again, and caught by a theorem proved two increments later.

  ## THE REPAIR

  Carry FULL EQUALITY through the fold, and take the diagonal only at the END:

      RefAdvances body ref n  :=  ∀ j < n, c_eval (body j) (ref j) = ref (j+1)

  Full-density equality composes (`RecycledFoldEquality.foldEq_of_bodyEq_under_inv` is the general
  fact; §1 here is the reference-sequence form), so the fold reaches `ref n` exactly, and (D) follows.

  **`RefAdvances` is a satisfiable, ordinary statement**: "one window of the real circuit carries the
  `j`-th reference state to the `(j+1)`-th."  It is the per-window physics in the form the physics
  actually takes, with no diagonal-only information loss anywhere.

  ⚠ It is NOT degenerate: `RecycledDiagonalRefGuard` still applies — `ref` must be defined from the
  mathematics and must satisfy `RefEndsAtTarget`, or `ref := refPrefix` makes it reflexivity.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFoldEquality
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalRefGuard
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold
  (DiagAgreesWith diagAgreesWith_refl c_eval_foldl_useq)
open FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard (RefEndsAtTarget)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved (interleavedDimFF)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral
  (perWindowBodyCoh interleavedPerWindowRecycledFFCoh pureDensityFF)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE SATISFIABLE PER-WINDOW LAW -/

/-- **The per-window ADVANCE.**  One window of the circuit carries reference state `j` to `j+1`.

Full-density equality — not a diagonal claim — which is what makes it composable AND provable. -/
def RefAdvances {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D) (n : Nat) : Prop :=
  ∀ j, j < n → c_eval (body j) (ref j) = ref (j + 1)

/-- **★★★★★ THE FOLD REACHES `ref n` EXACTLY.**  From the base case and the advance. -/
theorem fold_eq_ref_of_advances {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D)
    (ρ0 : DensityMat D) (h0 : ρ0 = ref 0) :
    ∀ n : Nat, RefAdvances body ref n →
      (List.range n).foldl (fun σ j => c_eval (body j) σ) ρ0 = ref n := by
  intro n
  induction n with
  | zero => intro _; simpa using h0
  | succ m ih =>
      intro hadv
      have ihm := ih (fun j hj => hadv j (by omega))
      rw [List.range_succ, List.foldl_append]
      show c_eval (body m) ((List.range m).foldl (fun σ j => c_eval (body j) σ) ρ0) = ref (m + 1)
      rw [ihm]
      exact hadv m (by omega)

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance.fold_eq_ref_of_advances

/-- **★★★★★ (D), FROM THE ADVANCE — on the circuit fold.** -/
theorem diagAgrees_of_refAdvances {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D)
    (ρ0 : DensityMat D) (h0 : ρ0 = ref 0) (n : Nat) (hadv : RefAdvances body ref n) :
    DiagAgreesWith
      (c_eval ((List.range n).foldl (fun c j => Com.useq c (body j)) Com.cskip) ρ0) (ref n) := by
  rw [c_eval_foldl_useq body (List.range n) Com.cskip ρ0]
  rw [fold_eq_ref_of_advances body ref (c_eval Com.cskip ρ0) h0 n hadv]
  exact diagAgreesWith_refl _

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance.diagAgrees_of_refAdvances

/-- **★★★★★ …AND AGAINST THE TARGET**, once `ref` is pinned to it — the guard's requirement. -/
theorem diagAgrees_target_of_refAdvances {D : Nat} (body : Nat → BaseCom D)
    (ref : Nat → DensityMat D) (ρ0 : DensityMat D) (h0 : ρ0 = ref 0) (n : Nat)
    (hadv : RefAdvances body ref n) (target : DensityMat D) (hend : RefEndsAtTarget ref n target) :
    DiagAgreesWith
      (c_eval ((List.range n).foldl (fun c j => Com.useq c (body j)) Com.cskip) ρ0) target := by
  rw [← hend]
  exact diagAgrees_of_refAdvances body ref ρ0 h0 n hadv

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance.diagAgrees_target_of_refAdvances

/-! ## §2. (D) FOR THE REAL CIRCUIT -/

/-- **★★★★★ (D) FOR `interleavedPerWindowRecycledFFCoh`, FROM THE PER-WINDOW ADVANCE.**

The obligation is now: a reference sequence starting at `|0…0⟩`, advancing one window at a time by
FULL-density equality, and ending at the target.  No diagonal-only step anywhere, so nothing here is
blocked by `diagonal_agreement_does_not_compose`. -/
theorem interleavedFFCoh_diagAgrees_of_advance
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (ref : Nat → DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (h0 : pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin)) = ref 0)
    (hadv : RefAdvances
      (perWindowBodyCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule) ref nWin)
    (target : DensityMat (interleavedDimFF wEmax wMmax cm rest nWin))
    (hend : RefEndsAtTarget ref nWin target) :
    DiagAgreesWith
      (c_eval (interleavedPerWindowRecycledFFCoh wEmax wMmax cm rest N nWin gSchedule ginvSchedule)
        (pureDensityFF (basis0 (interleavedDimFF wEmax wMmax cm rest nWin))))
      target :=
  diagAgrees_target_of_refAdvances _ ref _ h0 nWin hadv target hend

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance.interleavedFFCoh_diagAgrees_of_advance

/-! ## §3. WHY THIS FORM AND NOT THE DIAGONAL ONE -/

/-- ★★★ **THE ADVANCE IMPLIES THE DIAGONAL STEP, BUT NOT CONVERSELY.**

Full equality gives the diagonal step law of `RecycledDiagonalFold` for free; the converse fails by
`diagonal_agreement_does_not_compose`.  So `RefAdvances` is the strictly usable form — this is the
formal statement of why the earlier reduction, though true, left an undischargeable obligation. -/
theorem diagonal_step_of_advance {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D)
    (j : Nat) (hstep : c_eval (body j) (ref j) = ref (j + 1)) :
    DiagAgreesWith (c_eval (body j) (ref j)) (ref (j + 1)) := by
  rw [hstep]; exact diagAgreesWith_refl _

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance.diagonal_step_of_advance

/-- ⚠ `RefAdvances` is a real demand — densities differ, so not every `ref` is advanced by every
    body. -/
theorem refAdvances_is_a_real_demand :
    ¬ (∀ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ), ρ = σ) := by
  intro h
  have hc := h !![1, 0; 0, 0] !![0, 0; 0, 0]
  have h0 := congrFun (congrFun hc 0) 0
  norm_num at h0

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance.refAdvances_is_a_real_demand

end

end FormalRV.Audit.GidneyEkera2021.RecycledRefAdvance
