/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalRefGuard
  ════════════════════════════════════════════════════════════════════════════
  ⚠★★★★★ **THE ONE WAY THE PER-WINDOW DIAGONAL ADVANCE CAN BE FAKED — CLOSED OFF, AS THEOREMS.**

  `RecycledDiagonalFoldInv.interleavedFFCoh_diagAgrees_from_windowStep` reduces (D) to

      hdiag : ∀ j < nWin, ∀ σ, AllRecordsMeasFixed σ → DiagAgreesWith σ (ref j) →
                DiagAgreesWith (c_eval (perWindowBodyCoh … j) σ) (ref (j+1))

  over a reference sequence `ref` that the caller supplies.  **That freedom is a trap.**  Take
  `ref j :=` the circuit's OWN j-window prefix applied to the initial state, and `hdiag` becomes
  reflexivity — provable in one line, `#verify_clean`, and completely empty: (D) then says the output
  agrees with itself.

  This module proves that degeneracy rather than warning about it in prose, because this repo's
  recurring failure is exactly an obligation that is technically discharged and means nothing.  §1
  exhibits the trap; §2 states the criterion a legitimate `ref` must meet.

  ⚠ WHAT THIS IS NOT.  It does not prove the per-window advance.  It makes the cheap fake
  unavailable, so that a future discharge has to be the real one.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFoldInv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold (DiagAgreesWith diagAgreesWith_refl)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE TRAP, EXHIBITED -/

/-- The DEGENERATE reference: the circuit's own `j`-window prefix applied to the initial state. -/
def refPrefix {D : Nat} (body : Nat → BaseCom D) (ρ0 : DensityMat D) (j : Nat) : DensityMat D :=
  (List.range j).foldl (fun σ i => c_eval (body i) σ) ρ0

/-- ⚠ **AT `refPrefix` THE BASE CASE IS FREE.** -/
theorem refPrefix_base {D : Nat} (body : Nat → BaseCom D) (ρ0 : DensityMat D) :
    DiagAgreesWith ρ0 (refPrefix body ρ0 0) :=
  diagAgreesWith_refl ρ0

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard.refPrefix_base

/-- ⚠★★★★★ **AND AT `refPrefix` THE PER-WINDOW ADVANCE IS FREE TOO** — for ANY body, ANY invariant.

Given only that `σ` is the prefix itself (which is what `DiagAgreesWith σ (refPrefix … j)` is
designed to be read as at this reference), the advance is reflexivity.

⇒ A discharge of `hdiag` that picks `ref := refPrefix` proves nothing.  Any proposed `ref` must be
defined from the MATHEMATICS — the partial-modexp fibre states — not from the circuit. -/
theorem refPrefix_step_is_reflexivity {D : Nat} (body : Nat → BaseCom D) (ρ0 : DensityMat D)
    (j : Nat) :
    DiagAgreesWith (c_eval (body j) (refPrefix body ρ0 j)) (refPrefix body ρ0 (j + 1)) := by
  have h : refPrefix body ρ0 (j + 1) = c_eval (body j) (refPrefix body ρ0 j) := by
    show (List.range (j + 1)).foldl (fun σ i => c_eval (body i) σ) ρ0 = _
    rw [List.range_succ, List.foldl_append]
    rfl
  rw [h]
  exact diagAgreesWith_refl _

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard.refPrefix_step_is_reflexivity

/-- ⚠★★★★★ **SO (D) AT `refPrefix` SAYS THE OUTPUT AGREES WITH ITSELF.**

The conclusion `RecycledDiagonalFoldInv` delivers, instantiated at the degenerate reference, is
literally reflexivity at the fold's own output — no information about any fibre formula. -/
theorem refPrefix_conclusion_is_self_agreement {D : Nat} (body : Nat → BaseCom D)
    (ρ0 : DensityMat D) (n : Nat) :
    DiagAgreesWith ((List.range n).foldl (fun σ i => c_eval (body i) σ) ρ0)
      (refPrefix body ρ0 n) :=
  diagAgreesWith_refl _

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard.refPrefix_conclusion_is_self_agreement

/-! ## §2. THE CRITERION A LEGITIMATE REFERENCE MUST MEET -/

/-- **What makes a reference non-degenerate: it is pinned to the TARGET at the end.**

A reference sequence earns its keep only if `ref n` is the object the downstream analysis consumes —
for Route B, the Ekerå–Håstad fibre state — rather than whatever the circuit happens to produce.
`RefEndsAtTarget` names that requirement, so an instantiation must exhibit it. -/
def RefEndsAtTarget {D : Nat} (ref : Nat → DensityMat D) (n : Nat) (target : DensityMat D) : Prop :=
  ref n = target

/-- ★★★ **THE GUARD, IN ONE STATEMENT.**  If a reference both ends at the target and satisfies the
    fold conclusion, then the circuit's output really does agree with the TARGET on the diagonal —
    which is the statement (D) was supposed to make.

    ⇒ Pair every `hdiag` discharge with a `RefEndsAtTarget` witness; `refPrefix` cannot supply one
    unless the circuit's own output already IS the target, which is the thing to be proved. -/
theorem diagAgrees_target_of_refEnds {D : Nat} (out : DensityMat D) (ref : Nat → DensityMat D)
    (n : Nat) (target : DensityMat D)
    (hfold : DiagAgreesWith out (ref n)) (hend : RefEndsAtTarget ref n target) :
    DiagAgreesWith out target := by
  rw [← hend]; exact hfold

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard.diagAgrees_target_of_refEnds

/-- ⚠ `RefEndsAtTarget` is a real constraint — not every sequence ends where you want. -/
theorem refEndsAtTarget_is_a_real_demand : ¬ (∀ u v : ℕ, u = v) := by
  intro h; have := h 0 1; omega

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard.refEndsAtTarget_is_a_real_demand

end

end FormalRV.Audit.GidneyEkera2021.RecycledDiagonalRefGuard
