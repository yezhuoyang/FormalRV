import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Basis.Readout.Readout

/-!
# Coherent record-only readout

This module proves coherent record-only readout using `roChain` and its label invariants. The channel
reads the source without resetting it: `roLoop_pair` and `roLoop_superposition` give the coherent
transfer, and `writeCell_frame` and `roLoop_frame` the frame facts. This is the final Cain–Xu and GE
program sweep, distinct from the `mzInto` reset sweep.
-/

set_option autoImplicit false
namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisReadout
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)

/-- Actual write-only loop, with its complete dephasing coefficient. -/
theorem roLoop_pair (dim B cb N : Nat)
    (hB : ∀ k, k < N → B + k < dim) (hcb : cb + N ≤ dim)
    (hsep : ∀ a b, a < N → b < N → B + a ≠ cb + b)
    (f g : Nat → Bool)
    (hf : ∀ k, k < N → f (cb + k) = false)
    (hg : ∀ k, k < N → g (cb + k) = false) :
    c_eval (roChain dim B cb N) (outerOf dim f g) =
      (if ∀ k, k < N → f (B + k) = g (B + k) then (1 : ℂ) else 0) •
        outerOf dim (roFold B cb N f) (roFold B cb N g) := by
  classical
  let σ : Nat → DensityMat dim := fun k =>
    (if ∀ j, j < k → f (B + j) = g (B + j) then (1 : ℂ) else 0) •
      outerOf dim (roFold B cb k f) (roFold B cb k g)
  have hstep : ∀ k, k < N →
      Triple (fun ρ => ρ = σ k) (writeCell dim (B + k) (cb + k))
        (fun ρ => ρ = σ (k + 1)) := by
    intro k hk
    apply Triple.exactState
    have hfclean : roFold B cb k f (cb + k) = false :=
      (roFold_slot_above B cb k f k le_rfl).trans (hf k hk)
    have hgclean : roFold B cb k g (cb + k) = false :=
      (roFold_slot_above B cb k g k le_rfl).trans (hg k hk)
    dsimp only [σ]
    rw [c_eval_smul, writeCell_pair_clean dim (B + k) (cb + k) (hB k hk)
      (by omega) _ _ hfclean hgclean, roFold_wire B cb N hsep k (by omega) f k hk,
      roFold_wire B cb N hsep k (by omega) g k hk, smul_smul,
      roFold_succ, roFold_succ, roAct, roAct,
      roFold_wire B cb N hsep k (by omega) f k hk,
      roFold_wire B cb N hsep k (by omega) g k hk]
    have hall : (∀ j, j < k + 1 → f (B + j) = g (B + j)) ↔
        (∀ j, j < k → f (B + j) = g (B + j)) ∧ f (B + k) = g (B + k) := by
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h, he⟩ j hj
        by_cases hlast : j = k
        · simpa [hlast] using! he
        · exact h j (by omega)
    simp only [hall]
    split_ifs <;> simp_all
  rw [roChain_eq_foldl]
  exact Triple.range (fun k => writeCell dim (B + k) (cb + k))
    (fun k ρ => ρ = σ k) N hstep (outerOf dim f g) (by simp [σ, roFold])

/-- Finite coherent inputs to the actual write-only loop; no diagonal-mixture premise. -/
theorem roLoop_superposition (dim B cb N : Nat)
    (hB : ∀ k, k < N → B + k < dim) (hcb : cb + N ≤ dim)
    (hsep : ∀ a b, a < N → b < N → B + a ≠ cb + b)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (hclean : ∀ a ∈ S, ∀ k, k < N → F a (cb + k) = false) :
    c_eval (roChain dim B cb N) (superOf dim S α F) =
      ∑ a ∈ S, ∑ b ∈ S,
        ((α a * star (α b)) *
          (if ∀ k, k < N → F a (B + k) = F b (B + k) then (1 : ℂ) else 0)) •
          outerOf dim (roFold B cb N (F a)) (roFold B cb N (F b)) := by
  classical
  rw [superOf, c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [c_eval_finset_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [c_eval_smul, roLoop_pair dim B cb N hB hcb hsep _ _
    (hclean a ha) (hclean b hb), smul_smul]

/-- A record write preserves every cell outside the record wire, even with an arbitrary
record input. Measurement may erase coherence but cannot alter those fixed cell values. -/
theorem writeCell_frame (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hoff : ∀ p ∈ L, p.1 ≠ r) :
    Triple (satCells dim L) (writeCell dim q r) (satCells dim L) := by
  apply triple_of_pair_support _ L L hL
  intro f g hf hg
  rw [writeCell_pair_channel dim q r hq hr]
  have hlabel (a : Nat → Bool) (ha : ∀ p ∈ L, a p.1 = p.2) :
      ∀ p ∈ L, (if a q then update a r (!a r) else a) p.1 = p.2 := by
    intro p hp
    have hfix := ha p hp
    have hne := hoff p hp
    split <;> simpa only [update, ite_eq_right hne] using! hfix
  exact satCells_smul _ (satCells_outerOf L hL _ _ (hlabel f hf) (hlabel g hg))

/-- The actual readout loop frames arbitrary supported states, through the canonical
loop rule. Only writes to the record band can change a cell value. -/
theorem roLoop_frame (dim B cb N : Nat)
    (hB : ∀ k, k < N → B + k < dim) (hcb : cb + N ≤ dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hoff : ∀ p ∈ L, ∀ k, k < N → p.1 ≠ cb + k) :
    Triple (satCells dim L) (roChain dim B cb N) (satCells dim L) := by
  rw [roChain_eq_foldl]
  exact Triple.range (fun k => writeCell dim (B + k) (cb + k))
    (fun _ => satCells dim L) N (fun k hk =>
      writeCell_frame dim (B + k) (cb + k) (hB k hk) (by omega) L hL
        (fun p hp => hoff p hp k hk))

#verify_clean writeCell_frame
#verify_clean roLoop_frame
#verify_clean roLoop_pair
#verify_clean roLoop_superposition

end FormalRV.QParamSpec.Hoare
