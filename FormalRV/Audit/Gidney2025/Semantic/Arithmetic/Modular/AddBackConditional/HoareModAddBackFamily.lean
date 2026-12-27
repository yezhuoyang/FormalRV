import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackPoststate

/-!
# Add-back conditional row: finite spectator labels

This module gives finite spectator labels for the persistent add-back's proposed conditional source row
(`label`, `Index`, `indices`, `encode`) and discharges pointwise the channel's clean-input premises and
selected output (`input_facts`, `output_label`, `selected_family`). The writer interpretation and the
binding to the parsed source row are separate obligations.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackFamily

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ModAddBackRow (flagW)
open HoareModAddBackPlacement (Layout)
open HoareModAddBackLabels (InputFacts afterAdd copied)
open HoareModAddBackChain (wrap result)
open HoareConstAddCoherent (labIn labOut)

def label (off bits cb rOff z b m : Nat) (q : Nat) : Bool :=
  if q = cb + rOff then m.testBit 0
  else labIn true off (bits + 1) cb (flagW bits) z 0 b q

theorem input_facts (dim off bits cb rOff z b : Nat)
    (h : Layout dim off bits cb rOff) :
    InputFacts off bits cb rOff b (label off bits cb rOff z b 0) := by
  have hd := h.records_after
  have hp := h.persistent_after
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [label, labIn, flagW, Nat.zero_testBit]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, true_and, ite_true]
  · intro k hk
    simp only [label, labIn, Nat.zero_testBit]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true]
  · intro k hk
    simp only [label, labIn]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true]
    congr 1
    omega
  · intro k hk
    simp only [label, labIn, Nat.zero_testBit]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · intro k hk
    simp only [label, labIn, flagW, Nat.zero_testBit, true_and]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
  · simp [label]

theorem output_label (dim off bits cb rOff p z b m q : Nat)
    (h : Layout dim off bits cb rOff) (hq : q < dim) :
    HoareModAddBackPoststate.output dim off bits cb rOff p b m
      (label off bits cb rOff z b 0) q =
        label off bits cb rOff z (result bits p b) m q := by
  have hd := h.records_after
  have hp := h.persistent_after
  by_cases hr : q = cb + rOff
  · subst q
    rw [HoareModAddBackPoststate.output_record]
    simp [label]
  by_cases hf : q = off + flagW bits
  · subst q
    rw [HoareModAddBackPoststate.output_flag _ _ _ _ _ _ _ _ _ h]
    simp only [label, labIn, flagW, Nat.zero_testBit, true_and]
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true]
  rw [HoareModAddBackPoststate.output_off _ _ _ _ _ _ _ _ _ _ hf hr]
  unfold afterAdd labOut labIn
  simp only [label, ite_eq_right hr, labIn, true_and, ite_eq_right hf]
  by_cases hrail : off ≤ q ∧ q < off + 3 * (bits + 1)
  · rw [ite_eq_left hrail, ite_eq_left hrail]
    rfl
  rw [ite_eq_right hrail, ite_eq_right hrail]
  by_cases hs : cb ≤ q ∧ q < cb + (bits + 1 - 1)
  · rw [ite_eq_left hs, ite_eq_left hs]
  rw [ite_eq_right hs, ite_eq_right hs]
  change (bitWord (copied off bits (label off bits cb rOff z b 0)) dim).testBit q = _
  rw [testBit_bitWord _ _ _ hq, HoareModAddBackLabels.copied_off _ _ _ _ hf]
  simp only [label, ite_eq_right hr, labIn, ite_eq_right hrail, true_and, ite_eq_right hf, ite_eq_right hs]

abbrev Index := Nat × Nat

def indices (dim bits : Nat) : Finset Index :=
  Finset.range (2 ^ dim) ×ˢ Finset.range (2 ^ (bits + 1))

def encode (dim : Nat) (i : Index) : Nat := i.1 + 2 ^ dim * i.2

theorem mem_indices (dim bits : Nat) (i : Index) :
    i ∈ indices dim bits ↔ i.1 < 2 ^ dim ∧ i.2 < 2 ^ (bits + 1) := by
  simp [indices]

theorem selected_family (dim off bits cb rOff p : Nat)
    (h : Layout dim off bits cb rOff) (a : Index → ℂ) (m : Fin (2 ^ 1)) :
    HoareXReadoutBranches.familyState dim (off + flagW bits) 1 (cb + rOff) 1
      (indices dim bits) a (fun i ↦ afterAdd dim off bits cb p i.2
        (label off bits cb rOff i.1 i.2 0)) m =
      superOf dim (indices dim bits) (fun i ↦ a i * (-1 : ℂ) ^ (m.val * wrap bits i.2))
        (fun i ↦ label off bits cb rOff i.1 (result bits p i.2) m.val) := by
  unfold HoareXReadoutBranches.familyState
  simp_rw [HoareModAddBackPoststate.phase_value]
  apply HoareCascadeConsume.superOf_congr_on
  intro i _ q hq
  exact output_label dim off bits cb rOff p i.1 i.2 m.val q h hq

#verify_clean input_facts
#verify_clean output_label
#verify_clean mem_indices
#verify_clean selected_family

end FormalRV.Audit.Gidney2025.HoareModAddBackFamily
