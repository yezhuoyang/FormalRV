/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledFoldEquality
  ════════════════════════════════════════════════════════════════════════
  ★★★★★ **WHICH PER-WINDOW ROUTE COMPOSES — proved both ways.**

  Closing (D) needs a per-window statement that survives the `nWin`-fold.  Two candidates present
  themselves, and it matters enormously which one is chosen:

    (i)  DIAGONAL agreement per window  —  `∀ idx, (c_eval A σ) idx idx = (c_eval B σ) idx idx`
    (ii) FULL DENSITY equality per window —  `c_eval A σ = c_eval B σ`

  §1 proves **(i) DOES NOT COMPOSE**: two densities can share a diagonal and, after one further
  conjugation, have different diagonals.  So a per-window diagonal law cannot be folded — window
  `j+1` acts on the whole state, not on its diagonal.  This is exactly why
  `RecycledEHInterleavedDeferral`'s per-window deliverable (E) is the FULL equality
  `perWindowBody_eq_perWindowBodyCoh` and not the weaker diagonal clause, and why
  `scIQFTAt_diag_records` (a diagonal-only identity) is orphaned from the fold.

  §2 proves **(ii) DOES COMPOSE**, generically: bodies that agree as channels on every state
  satisfying a carried invariant have equal folds.  This is the pattern `interleavedFF_eq_coh` uses
  concretely, lifted to arbitrary bodies so the next circuit-to-circuit comparison can reuse it
  instead of re-running the induction.

  ⇒ The practical consequence, and the reason this module exists: any attack on the per-window
  advance must be phrased as a FULL-DENSITY equality against a mathematically-defined reference, or
  as a circuit-to-circuit full equality.  A diagonal-only per-window law is a dead end, and §1 is the
  proof rather than an opinion.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFoldInv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ DIAGONAL AGREEMENT DOES NOT COMPOSE -/

/-- **★★★★★ SHARING A DIAGONAL IS NOT PRESERVED BY A FURTHER STEP.**

Witness: `ρ₁ = !![1/2,1/2;1/2,1/2]` (a coherent superposition) and `ρ₂ = !![1/2,0;0,1/2]` (the mixed
state) have the SAME diagonal `(1/2, 1/2)`.  Conjugating both by `M = !![1,1;1,-1]` gives `!![2,0;0,0]`
and `!![1,0;0,1]`, whose diagonals differ at index `0` (`2 ≠ 1`).

⇒ A per-window law of the form "the diagonals agree" cannot be folded: the next window sees the whole
state, and the off-diagonal coherences it ignored are exactly what changes the next diagonal. -/
theorem diagonal_agreement_does_not_compose :
    ∃ (ρ₁ ρ₂ M : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i, ρ₁ i i = ρ₂ i i)
        ∧ ¬ (∀ i, (M * ρ₁ * M.conjTranspose) i i = (M * ρ₂ * M.conjTranspose) i i) := by
  refine ⟨!![1/2, 1/2; 1/2, 1/2], !![1/2, 0; 0, 1/2], !![1, 1; 1, -1], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro h
    have h0 := h 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h0

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality.diagonal_agreement_does_not_compose

/-! ## §2. FULL-DENSITY EQUALITY DOES COMPOSE -/

/-- **★★★★★ BODIES THAT AGREE ON AN INVARIANT-CLOSED SET HAVE EQUAL FOLDS.**

If `bodyA j` and `bodyB j` act identically on every state satisfying `Inv`, and `Inv` is carried by
`bodyA`, then the two `n`-fold circuits act identically on any `Inv`-satisfying input.

This is the composable law.  `RecycledEHInterleavedDeferral.interleavedFF_eq_coh` is precisely this
at `bodyA := perWindowBody`, `bodyB := perWindowBodyCoh`, `Inv := AllRecordsMeasFixed`; stating it
generically means the next circuit-to-circuit comparison does not repeat the induction. -/
theorem foldEq_of_bodyEq_under_inv {D : Nat} (bodyA bodyB : Nat → BaseCom D)
    (Inv : DensityMat D → Prop) (ρ0 : DensityMat D) (hinv0 : Inv ρ0) :
    ∀ n : Nat,
      (∀ j, j < n → ∀ σ : DensityMat D, Inv σ → Inv (c_eval (bodyA j) σ)) →
      (∀ j, j < n → ∀ σ : DensityMat D, Inv σ → c_eval (bodyA j) σ = c_eval (bodyB j) σ) →
      Inv ((List.range n).foldl (fun σ j => c_eval (bodyA j) σ) ρ0)
        ∧ (List.range n).foldl (fun σ j => c_eval (bodyA j) σ) ρ0
            = (List.range n).foldl (fun σ j => c_eval (bodyB j) σ) ρ0 := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨by simpa using hinv0, rfl⟩
  | succ m ih =>
      intro hc he
      have ihm := ih (fun j hj => hc j (by omega)) (fun j hj => he j (by omega))
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      refine ⟨hc m (by omega) _ ihm.1, ?_⟩
      show c_eval (bodyA m) _ = c_eval (bodyB m) _
      rw [← ihm.2]
      exact he m (by omega) _ ihm.1

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality.foldEq_of_bodyEq_under_inv

/-- **The same, on the CIRCUIT folds.** -/
theorem circuit_foldEq_of_bodyEq_under_inv {D : Nat} (bodyA bodyB : Nat → BaseCom D)
    (Inv : DensityMat D → Prop) (ρ0 : DensityMat D) (hinv0 : Inv ρ0) (n : Nat)
    (hc : ∀ j, j < n → ∀ σ : DensityMat D, Inv σ → Inv (c_eval (bodyA j) σ))
    (he : ∀ j, j < n → ∀ σ : DensityMat D, Inv σ → c_eval (bodyA j) σ = c_eval (bodyB j) σ) :
    c_eval ((List.range n).foldl (fun c j => Com.useq c (bodyA j)) Com.cskip) ρ0
      = c_eval ((List.range n).foldl (fun c j => Com.useq c (bodyB j)) Com.cskip) ρ0 := by
  rw [FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.c_eval_foldl_useq bodyA
        (List.range n) Com.cskip ρ0,
      FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.c_eval_foldl_useq bodyB
        (List.range n) Com.cskip ρ0]
  exact (foldEq_of_bodyEq_under_inv bodyA bodyB Inv (c_eval Com.cskip ρ0) hinv0 n hc he).2

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality.circuit_foldEq_of_bodyEq_under_inv

/-! ## §3. AND FULL EQUALITY IMPLIES THE DIAGONAL — the direction that IS free -/

/-- Full-density equality gives diagonal agreement (the converse of §1's failure direction). -/
theorem diagAgrees_of_eq {D : Nat} (ρ σ : DensityMat D) (h : ρ = σ) :
    FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.DiagAgreesWith ρ σ := by
  rw [h]; exact FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.diagAgreesWith_refl σ

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality.diagAgrees_of_eq

/-- ⚠ **THE INVARIANT-CLOSURE HYPOTHESIS IS LOAD-BEARING** — without `Inv` the bodies would have to
    agree on ALL states, which is a strictly stronger demand than the deferral file discharges
    (`perWindowBody_eq_perWindowBodyCoh` genuinely needs `RecordsMeasFixed`). -/
theorem invariant_restriction_is_weaker {D : Nat} (bodyA bodyB : Nat → BaseCom D)
    (Inv : DensityMat D → Prop)
    (h : ∀ j (σ : DensityMat D), c_eval (bodyA j) σ = c_eval (bodyB j) σ) :
    ∀ j (σ : DensityMat D), Inv σ → c_eval (bodyA j) σ = c_eval (bodyB j) σ :=
  fun j σ _ => h j σ

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality.invariant_restriction_is_weaker

end

end FormalRV.Audit.GidneyEkera2021.RecycledFoldEquality
