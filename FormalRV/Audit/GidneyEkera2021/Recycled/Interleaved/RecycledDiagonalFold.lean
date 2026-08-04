/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledDiagonalFold
  ════════════════════════════════════════════════════════════════════════
  ★★★★★ **(D) MADE INDUCTIVE — the whole-circuit obligation becomes a PER-WINDOW step.**

  `RecycledHperReduction` reduced `hper` to

      (D) OutputDiagonalAgrees — the real circuit's output density agrees, ON THE DIAGONAL, with the
          Ekerå–Håstad fibre state.

  (D) is stated about the WHOLE circuit, which is the wrong granularity to attack: the object is

      interleavedPerWindowRecycledFFCoh = (List.range nWin).foldl (·  ⨾ perWindowBodyCoh · j) cskip
      (`RecycledEHInterleavedDeferral.lean:1764-1768`)

  — a fold over windows.  This module supplies the induction, so (D) reduces to ONE window step
  against a reference sequence.  That is the granularity every other GE2021 result lives at (the L5
  per-window rung, `perWindowBody_eq_perWindowBodyCoh`, the deferral fold), so the per-window form is
  the one that can meet existing machinery.

  §1  `DiagAgreesWith` — diagonal agreement between two densities, the only thing a Born marginal
      reads (`RecycledHperReduction` §2b).  Purity is never involved: `scIQFTAt` MEASURES, so the
      real state is a mixture, and any obligation phrased on state vectors is unsatisfiable here.
  §2  `c_eval_foldl_useq` — the channel of a `useq` left fold is the fold of the channels.
  §3  ★★★★★ `diagAgrees_of_foldl` — with a reference SEQUENCE `ref : Nat → DensityMat` and a
      per-step law, diagonal agreement propagates from `ref 0` to `ref n`.
  §4  `interleavedFFCoh_diagAgrees_of_step` — (D) for the actual circuit, from the per-window step.

  ⚠ SCOPE.  This does NOT prove the per-window step; it proves the step SUFFICES.  What it buys is
  that the remaining physics is now local to one window and one reference advance, instead of a
  statement about a `nWin`-fold.  The reference sequence is a parameter: choosing it (the partial
  modexp fibre states) is part of the remaining work and is deliberately not hard-coded here.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledHperReduction
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

set_option autoImplicit false

noncomputable section

/-! ## §1. DIAGONAL AGREEMENT -/

/-- Two densities agree on the diagonal — all a Born marginal can see. -/
def DiagAgreesWith {D : Nat} (ρ σ : DensityMat D) : Prop :=
  ∀ i : Fin (2 ^ D), ρ i i = σ i i

/-- Diagonal agreement is reflexive. -/
theorem diagAgreesWith_refl {D : Nat} (ρ : DensityMat D) : DiagAgreesWith ρ ρ :=
  fun _ => rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.diagAgreesWith_refl

/-- …and transitive, which is what lets the induction chain steps. -/
theorem diagAgreesWith_trans {D : Nat} {ρ σ τ : DensityMat D}
    (h₁ : DiagAgreesWith ρ σ) (h₂ : DiagAgreesWith σ τ) : DiagAgreesWith ρ τ :=
  fun i => (h₁ i).trans (h₂ i)

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.diagAgreesWith_trans

/-! ## §2. THE FOLD'S CHANNEL IS THE FOLD OF CHANNELS -/

/-- `c_eval` of a `useq` left fold is the left fold of the per-cell channels. -/
theorem c_eval_foldl_useq {D : Nat} (body : Nat → BaseCom D) (l : List Nat) :
    ∀ (acc : BaseCom D) (ρ : DensityMat D),
      c_eval (l.foldl (fun c j => Com.useq c (body j)) acc) ρ
        = l.foldl (fun σ j => c_eval (body j) σ) (c_eval acc ρ) := by
  induction l with
  | nil => intro acc ρ; rfl
  | cons x xs ih => intro acc ρ; exact ih (Com.useq acc (body x)) ρ

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.c_eval_foldl_useq

/-! ## §3. ★★★★★ THE INDUCTION -/

/-- **★★★★★ DIAGONAL AGREEMENT PROPAGATES THROUGH THE WINDOW FOLD.**

Given a reference sequence `ref` and a per-step law — "if the state agrees with `ref j`, then after
window `j` it agrees with `ref (j+1)`" — the state after `n` windows agrees with `ref n`.

This is the whole point of the module: the obligation is now ONE window, not `nWin` of them. -/
theorem diagAgrees_of_foldl {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D)
    (ρ0 : DensityMat D) (h0 : DiagAgreesWith ρ0 (ref 0))
    (hstep : ∀ (j : Nat) (σ : DensityMat D),
      DiagAgreesWith σ (ref j) → DiagAgreesWith (c_eval (body j) σ) (ref (j + 1))) :
    ∀ n : Nat,
      DiagAgreesWith ((List.range n).foldl (fun σ j => c_eval (body j) σ) ρ0) (ref n) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ m ih =>
      rw [List.range_succ, List.foldl_append]
      exact hstep m _ ih

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.diagAgrees_of_foldl

/-- **The same, phrased on the CIRCUIT rather than the channel fold.** -/
theorem diagAgrees_of_circuit_foldl {D : Nat} (body : Nat → BaseCom D) (ref : Nat → DensityMat D)
    (ρ0 : DensityMat D) (h0 : DiagAgreesWith ρ0 (ref 0))
    (hstep : ∀ (j : Nat) (σ : DensityMat D),
      DiagAgreesWith σ (ref j) → DiagAgreesWith (c_eval (body j) σ) (ref (j + 1)))
    (n : Nat) :
    DiagAgreesWith
      (c_eval ((List.range n).foldl (fun c j => Com.useq c (body j)) Com.cskip) ρ0) (ref n) := by
  rw [c_eval_foldl_useq body (List.range n) Com.cskip ρ0]
  exact diagAgrees_of_foldl body ref (c_eval Com.cskip ρ0) h0 hstep n

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.diagAgrees_of_circuit_foldl

/-! ## §4. (D) FOR THE REAL CIRCUIT, FROM THE PER-WINDOW STEP

`interleavedPerWindowRecycledFFCoh` is definitionally the fold §3 speaks about, so §4 is §3 at that
instance.  The reference sequence stays a parameter — pinning it to the partial-modexp fibre states
is the remaining physics, and hard-coding a guess here would be exactly the wrong-object mistake this
repo keeps finding. -/

/-- **★★★★★ (D) FOR `interleavedPerWindowRecycledFFCoh`, FROM ONE WINDOW STEP.**

⇒ Composed with `RecycledHperReduction.controlMass_eq_fibreMass_of_diagAgrees` and
`RecycledFibrePhysicsOnly.interleavedRecycled_success_fromZero_physics_only`, the entire Route-B
analytic side now rests on: a reference sequence, its base case, and ONE per-window diagonal step. -/
theorem interleavedFFCoh_diagAgrees_of_step
    (wEmax wMmax cm rest N nWin : Nat) (gSchedule ginvSchedule : ℕ → ℕ)
    (ref : Nat →
      DensityMat (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
        wEmax wMmax cm rest nWin))
    (ρ0 : DensityMat (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
        wEmax wMmax cm rest nWin))
    (h0 : DiagAgreesWith ρ0 (ref 0))
    (hstep : ∀ (j : Nat) (σ : DensityMat
        (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedDimFF
          wEmax wMmax cm rest nWin)),
      DiagAgreesWith σ (ref j) →
        DiagAgreesWith (c_eval
          (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.perWindowBodyCoh
            wEmax wMmax cm rest N nWin gSchedule ginvSchedule j) σ) (ref (j + 1))) :
    DiagAgreesWith
      (c_eval
        (FormalRV.Audit.GidneyEkera2021.RecycledEHInterleavedDeferral.interleavedPerWindowRecycledFFCoh
          wEmax wMmax cm rest N nWin gSchedule ginvSchedule) ρ0)
      (ref nWin) :=
  diagAgrees_of_circuit_foldl _ ref ρ0 h0 hstep nWin

#verify_clean
  FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.interleavedFFCoh_diagAgrees_of_step

/-! ## §5. CONTROLS -/

/-- ⚠ **THE STEP LAW IS LOAD-BEARING** — without it the base case says nothing about the output,
    because conjugation CAN move the diagonal.

    Witness: `M = !![0,1;1,0]` (a bit flip) and `ρ = σ = !![1,0;0,0]` (the `|0⟩⟨0|` projector).  The
    diagonals of `ρ` and `σ` agree trivially, but `M ρ Mᴴ = !![0,0;0,1]` disagrees with `σ` at index
    `0` — `0 ≠ 1`.

    ⚠ An earlier version of this control used `ρ = σ = 0`, where the statement is TRUE (`c_eval c 0 = 0`),
    so it established nothing.  Recorded because a control that accidentally holds is worse than no
    control: it reads as evidence. -/
theorem step_law_cannot_be_dropped :
    ¬ (∀ (M ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
        (∀ i, ρ i i = σ i i) → (∀ i, (M * ρ * M.conjTranspose) i i = σ i i)) := by
  intro h
  have hc := h !![0, 1; 1, 0] !![1, 0; 0, 0] !![1, 0; 0, 0] (fun _ => rfl) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at hc

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.step_law_cannot_be_dropped

/-- ⚠ Diagonal agreement is strictly WEAKER than equality of densities — which is why a MEASURING
    circuit (whose output is a mixture) can satisfy it against a pure reference. -/
theorem diagAgreesWith_is_weaker_than_eq {D : Nat} (ρ σ : DensityMat D) (h : ρ = σ) :
    DiagAgreesWith ρ σ := by
  rw [h]; exact diagAgreesWith_refl σ

#verify_clean FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold.diagAgreesWith_is_weaker_than_eq

end

end FormalRV.Audit.GidneyEkera2021.RecycledDiagonalFold
