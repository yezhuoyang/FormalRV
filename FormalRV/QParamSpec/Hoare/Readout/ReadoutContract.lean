import FormalRV.QParamSpec.Hoare.Readout.Readout
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasureContract

/-!
# Fixed-word contract of the readout loop

This module proves `roLoop_word_contract`: the write-only readout loop satisfies its fixed-word
contract on arbitrary supported states, with `roChain_comOK` for well-formedness. Fresh physical
record cells are part of the input assertion.
-/
set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisReadout FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-- Well-formedness of the shared readout loop, independent of any paper. -/
theorem roChain_comOK (dim B cb n : Nat)
    (hB : B + n ≤ dim) (hcb : cb + n ≤ dim) : ComOK (roChain dim B cb n) := by
  induction n with
  | zero => exact .cskip
  | succ n ih =>
    exact .useq (ih (by omega) (by omega))
      (.meas (by omega) (.embedU (.app1 (by omega))) .cskip)

theorem roLoop_word_contract (dim B cb n u : Nat)
    (hB : B + n ≤ dim) (hcb : cb + n ≤ dim)
    (hsep : ∀ a b, a < n → b < n → B + a ≠ cb + b) :
    Triple (satCells dim (zeroBandCells cb n ++ wordBandCells B n u))
      (roChain dim B cb n)
      (satCells dim (wordBandCells B n u ++ wordBandCells cb n u)) := by
  have hin : ∀ p ∈ zeroBandCells cb n ++ wordBandCells B n u, p.1 < dim := by
    intro p hp
    simp only [zeroBandCells, wordBandCells, List.mem_append] at hp
    rcases hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;>
      rw [List.mem_range] at hk <;> dsimp only <;> omega
  have hout : ∀ p ∈ wordBandCells B n u ++ wordBandCells cb n u, p.1 < dim := by
    intro p hp
    simp only [wordBandCells, List.mem_append] at hp
    rcases hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;>
      rw [List.mem_range] at hk <;> dsimp only <;> omega
  have hclean (f : Nat → Bool)
      (hf : ∀ p ∈ zeroBandCells cb n ++ wordBandCells B n u, f p.1 = p.2)
      (k : Nat) (hk : k < n) : f (cb + k) = false :=
    hf _ (List.mem_append_left _ ((mem_zeroBandCells cb n _).mpr ⟨k, hk, rfl⟩))
  have hword (f : Nat → Bool)
      (hf : ∀ p ∈ zeroBandCells cb n ++ wordBandCells B n u, f p.1 = p.2)
      (k : Nat) (hk : k < n) : f (B + k) = Nat.testBit u k :=
    hf _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
  have hlabel (f : Nat → Bool)
      (hf : ∀ p ∈ zeroBandCells cb n ++ wordBandCells B n u, f p.1 = p.2) :
      ∀ p ∈ wordBandCells B n u ++ wordBandCells cb n u,
        roFold B cb n f p.1 = p.2 := by
    intro p hp
    simp only [wordBandCells, List.mem_append] at hp
    rcases hp with hp | hp <;>
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp <;> rw [List.mem_range] at hk
    · exact (roFold_wire B cb n hsep n le_rfl f k hk).trans (hword f hf k hk)
    · exact (roFold_slot B cb n hsep n le_rfl f k hk).trans (hword f hf k hk)
  apply triple_of_pair_support _ _ _ hin
  intro f g hf hg
  rw [roLoop_pair dim B cb n (fun k hk ↦ by omega) hcb hsep f g
    (hclean f hf) (hclean g hg)]
  exact satCells_smul _ (satCells_outerOf _ hout _ _ (hlabel f hf) (hlabel g hg))

#verify_clean roChain_comOK
#verify_clean roLoop_word_contract
end FormalRV.QParamSpec.Hoare
