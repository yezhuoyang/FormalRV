import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackDelta

/-!
# Add-back cell lists as conditional-family labels

This module shows that the existing add-back cell lists are the input and output labels of the conditional
family: `input_facts`, `input_label`, `output_facts`, `output_fit` and `output_off_records`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackBasisLabels

open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareAddNoCarry (dataCellsAt dataCells rail)
open HoareModAddBackPlacement (Layout data input output)
open HoareModAddBackFamily (label)
open HoareModAddBackLabels (InputFacts)
open HoareModAddBackChain (records)
open HoareConstAddCoherent (labIn)
open ModAddBackRow (flagW)

theorem input_facts (off bits cb rOff b : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ input off bits cb rOff b, f p.1 = p.2) :
    InputFacts off bits cb rOff b f := by
  have hd : ∀ p ∈ data off bits b, f p.1 = p.2 :=
    fun p hp ↦ hf p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
  have hr : ∀ p ∈ records bits cb rOff, f p.1 = p.2 :=
    fun p hp ↦ hf p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
  refine ⟨hf _ List.mem_cons_self, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    apply hd (off + 3 * k, false)
    apply List.mem_map.mpr
    refine ⟨(3 * k, false), ?_, rfl⟩
    simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, by simp⟩)
  · intro k hk
    apply hd (off + (3 * k + 1), b.testBit k)
    apply List.mem_map.mpr
    refine ⟨(3 * k + 1, b.testBit k), ?_, rfl⟩
    simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
  · intro k hk
    apply hd (off + (3 * k + 2), false)
    apply List.mem_map.mpr
    refine ⟨(3 * k + 2, false), ?_, rfl⟩
    simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨k, hk, by simp⟩
  · intro k hk
    exact hr _ (List.mem_append_left _ ((mem_zeroBandCells cb bits _).mpr ⟨k, hk, rfl⟩))
  · exact hr _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem input_label (dim off bits cb rOff b : Nat) (f : Nat → Bool)
    (hf : ∀ p ∈ input off bits cb rOff b, f p.1 = p.2) :
    ∀ q, q < dim → f q = label off bits cb rOff (bitWord f dim) b 0 q := by
  have hh := input_facts off bits cb rOff b f hf
  have hs := HoareConstAddCoherent.labIn_of_facts true dim off (bits + 1) cb
    (flagW bits) 0 b f (by intro _; simpa using! hh.flag) hh.rail0 hh.rail1 hh.rail2
      (fun k hk ↦ hh.scratch k (by omega))
  intro q hq
  by_cases hr : q = cb + rOff
  · subst q
    simpa [label] using! hh.persistent
  · rw [label, ite_eq_right hr]
    exact hs q hq

theorem output_facts (dim off bits cb rOff z b m : Nat)
    (h : Layout dim off bits cb rOff) :
    ∀ p ∈ output off bits b, label off bits cb rOff z b m p.1 = p.2 := by
  have hd := h.records_after
  have hp := h.persistent_after
  intro p hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · simp only [label, labIn, flagW, Nat.zero_testBit, true_and]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true]
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
  simp only [dataCells, rail, List.mem_append, List.mem_map, List.mem_range] at hq
  rcases hq with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · simp only [label, labIn, Nat.zero_testBit, Nat.add_zero]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · simp only [label, labIn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    congr 1
    omega
  · simp only [label, labIn, Nat.zero_testBit]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]

theorem output_fit (dim off bits cb rOff b : Nat) (h : Layout dim off bits cb rOff) :
    ∀ p ∈ output off bits b, p.1 < dim := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · have hd := h.records_after
    have hf := h.records_fit
    dsimp
    unfold flagW
    omega
  · exact HoareModAddBackPlacement.data_fit dim off bits cb rOff b h p hp

theorem output_off_records (dim off bits cb rOff b : Nat)
    (h : Layout dim off bits cb rOff) :
    ∀ p ∈ output off bits b, ¬ (cb ≤ p.1 ∧ p.1 < cb + bits) := by
  have hd := h.records_after
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · dsimp
    unfold flagW
    omega
  · have hh := HoareAddNoCarry.dataCellsAt_bound off (bits + 1) 0 b p hp
    omega

#verify_clean input_facts
#verify_clean input_label
#verify_clean output_facts
#verify_clean output_fit
#verify_clean output_off_records

end FormalRV.Audit.Gidney2025.HoareModAddBackBasisLabels
