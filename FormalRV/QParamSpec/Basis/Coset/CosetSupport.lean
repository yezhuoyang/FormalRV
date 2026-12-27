import FormalRV.QParamSpec.Basis.Coset.CosetAdditionValidity
import Mathlib.Data.Finset.SymmDiff

/-!
# Support counts for coherent finite-coset addition

This module counts supports for the existing coherent finite-coset addition. The two-endpoint identity
implies a support discrepancy of at most two per spectator label (`coset_support_symmDiff_subset`,
`coset_support_symmDiff_card_le_two`, `relocAdder_support_symmDiff_card_le_two`), so `R` spectator
labels give at most `2*R` changed labels (`card_symmDiff_biUnion_le_sum`,
`labelled_relocAdder_support_card_le`), while the support cardinality itself is preserved
(`encReloc_coset_injOn`, `relocAdder_coset_injOn`, `labelled_coset_support_card`,
`labelled_relocAdder_support_card`). Arbitrary embeddings can only decrease this count; no new gate
interpreter or quantum state semantics is defined.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisCosetSupport

open scoped BigOperators symmDiff Classical
open FormalRV.QParamSpec.BasisCosetAdditionValidity
open FormalRV.QParamSpec.BasisEncodingValidity
open FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParamSpec.QParamSpec (BasisFn)

private theorem mem_image_iff_indicator_pos {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (z : β) :
    z ∈ s.image f ↔ 0 < ∑ j ∈ s, if f j = z then (1 : ℤ) else 0 := by
  simp [Finset.sum_boole, Finset.card_pos, Finset.mem_image, Finset.Nonempty]

/-- Every support discrepancy is one of the two endpoints of the existing sum identity. -/
theorem coset_support_symmDiff_subset {β : Type*} [DecidableEq β]
    (encode : Nat → β) (bits cm N offset addend : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N) :
    ((Finset.range (2 ^ cm)).image
        (fun j ↦ encode ((offset + j * N + addend) % 2 ^ bits)) ∆
      (Finset.range (2 ^ cm)).image
        (fun j ↦ encode ((offset + addend) % N + j * N))) ⊆
      {encode ((offset + (2 ^ cm - 1) * N + addend) % 2 ^ bits),
        encode ((offset + addend) % N)} := by
  intro z hz
  by_contra hout
  have hlast : encode ((offset + (2 ^ cm - 1) * N + addend) % 2 ^ bits) ≠ z := by
    intro h
    exact hout (by simp [h])
  have hfirst : encode ((offset + addend) % N) ≠ z := by
    intro h
    exact hout (by simp [h])
  have heq := coset_add_sum_boundary (fun x ↦ if encode x = z then (1 : ℤ) else 0)
    bits cm N offset addend hfit hoff hadd
  simp only [hlast, hfirst, ite_false, sub_self, ite_self] at heq
  have heq' : (∑ j ∈ Finset.range (2 ^ cm),
      if encode ((offset + j * N + addend) % 2 ^ bits) = z then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (2 ^ cm),
        if encode ((offset + addend) % N + j * N) = z then (1 : ℤ) else 0 :=
    sub_eq_zero.mp heq
  have hm := mem_image_iff_indicator_pos (Finset.range (2 ^ cm))
    (fun j ↦ encode ((offset + j * N + addend) % 2 ^ bits)) z
  have hi := mem_image_iff_indicator_pos (Finset.range (2 ^ cm))
    (fun j ↦ encode ((offset + addend) % N + j * N)) z
  rw [heq'] at hm
  rcases Finset.mem_symmDiff.mp hz with ⟨ha, hni⟩ | ⟨hi', hna⟩
  · exact hni (hi.mpr (hm.mp ha))
  · exact hna (hm.mpr (hi.mp hi'))

/-- One finite coset addition changes at most two support labels, including final-word wrap. -/
theorem coset_support_symmDiff_card_le_two {β : Type*} [DecidableEq β]
    (encode : Nat → β) (bits cm N offset addend : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N) :
    ((Finset.range (2 ^ cm)).image
        (fun j ↦ encode ((offset + j * N + addend) % 2 ^ bits)) ∆
      (Finset.range (2 ^ cm)).image
        (fun j ↦ encode ((offset + addend) % N + j * N))).card ≤ 2 := by
  apply (Finset.card_le_card
    (coset_support_symmDiff_subset encode bits cm N offset addend hfit hoff hadd)).trans
  simpa using! Finset.card_insert_le
    (encode ((offset + (2 ^ cm - 1) * N + addend) % 2 ^ bits))
    {encode ((offset + addend) % N)}

/-- The support bound is about the existing relocated adder's actual basis action. -/
theorem relocAdder_support_symmDiff_card_le_two {β : Type*} [DecidableEq β]
    (embed : BasisFn → β) (bits cm N offset addend accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : offset < N) (hadd : addend < N) :
    ((Finset.range (2 ^ cm)).image (fun j ↦ embed
        (FormalRV.Arithmetic.Gate.applyNat
          (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
          (encReloc bits accBase addBase (offset + j * N) addend))) ∆
      (Finset.range (2 ^ cm)).image (fun j ↦ embed
        (encReloc bits accBase addBase ((offset + addend) % N + j * N) addend))).card ≤ 2 := by
  have hNq : N ≤ 2 ^ bits := by nlinarith [Nat.two_pow_pos cm]
  have hact : (Finset.range (2 ^ cm)).image (fun j ↦ embed
      (FormalRV.Arithmetic.Gate.applyNat
        (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
        (encReloc bits accBase addBase (offset + j * N) addend))) =
      (Finset.range (2 ^ cm)).image (fun j ↦ embed
        (encReloc bits accBase addBase ((offset + j * N + addend) % 2 ^ bits) addend)) := by
    apply Finset.image_congr
    intro j hj
    dsimp only
    rw [← relocAdder_applyNat accBase addBase bits hv,
      relocAdder_encReloc bits accBase addBase (offset + j * N) addend hv
        (coset_term_lt bits cm N offset j hfit hoff (Finset.mem_range.mp hj))
        (lt_of_lt_of_le hadd hNq)]
  rw [hact]
  exact coset_support_symmDiff_card_le_two
    (fun x ↦ embed (encReloc bits accBase addBase x addend))
    bits cm N offset addend hfit hoff hadd

/-- The discrepancy of spectator-labelled unions is bounded by the sum of their
individual discrepancies. This bound needs no disjointness or embedding assumptions. -/
theorem card_symmDiff_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (labels : Finset α) (actual ideal : α → Finset β) :
    (labels.biUnion actual ∆ labels.biUnion ideal).card ≤
      ∑ a ∈ labels, (actual a ∆ ideal a).card := by
  have hs : labels.biUnion actual ∆ labels.biUnion ideal ⊆
      labels.biUnion (fun a ↦ actual a ∆ ideal a) := by
    intro z hz
    rcases Finset.mem_symmDiff.mp hz with ⟨ha, hni⟩ | ⟨hi, hna⟩
    · obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp ha
      refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_symmDiff.mpr (Or.inl ⟨hza, ?_⟩)⟩
      intro hi
      exact hni (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
    · obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hi
      refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_symmDiff.mpr (Or.inr ⟨hza, ?_⟩)⟩
      intro hi
      exact hna (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
  exact (Finset.card_le_card hs).trans Finset.card_biUnion_le

/-- Per-label table values and offsets give at most `2*R` changed labels for `R` spectators.
`embed` inserts the existing local encoding into the larger basis; no injectivity is needed
for this upper bound. Circuit frame and address-layout pins remain the caller's obligations. -/
theorem labelled_relocAdder_support_card_le {α β : Type*} [DecidableEq β]
    (labels : Finset α) (embed : α → BasisFn → β) (offset addend : α → Nat)
    (bits cm N accBase addBase : Nat) (hv : accBase + bits ≤ addBase)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : ∀ a ∈ labels, offset a < N) (hadd : ∀ a ∈ labels, addend a < N) :
    ((labels.biUnion fun a ↦ (Finset.range (2 ^ cm)).image (fun j ↦ embed a
        (FormalRV.Arithmetic.Gate.applyNat
          (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
          (encReloc bits accBase addBase (offset a + j * N) (addend a))))) ∆
      (labels.biUnion fun a ↦ (Finset.range (2 ^ cm)).image (fun j ↦ embed a
        (encReloc bits accBase addBase ((offset a + addend a) % N + j * N)
          (addend a))))).card ≤ 2 * labels.card := by
  apply (card_symmDiff_biUnion_le_sum labels _ _).trans
  calc
    _ ≤ ∑ a ∈ labels, 2 := Finset.sum_le_sum fun a ha ↦
      relocAdder_support_symmDiff_card_le_two (embed a) bits cm N (offset a) (addend a)
        accBase addBase hv hfit (hoff a ha) (hadd a ha)
    _ = 2 * labels.card := by simp [Nat.mul_comm]

/-- Capacity and register separation make every finite-coset representative distinct. -/
theorem encReloc_coset_injOn (bits cm N offset addend accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : offset < N) (hadd : addend < N) :
    Set.InjOn (fun j ↦ encReloc bits accBase addBase (offset + j * N) addend)
      (Finset.range (2 ^ cm) : Set Nat) := by
  intro i hi j hj he
  have hNq : N ≤ 2 ^ bits := by nlinarith [Nat.two_pow_pos cm]
  have hxi := coset_term_lt bits cm N offset i hfit hoff (Finset.mem_range.mp hi)
  have hxj := coset_term_lt bits cm N offset j hfit hoff (Finset.mem_range.mp hj)
  have hy := lt_of_lt_of_le hadd hNq
  have hd := congrArg (FormalRV.Arithmetic.decodeReg (fun k ↦ accBase + k) bits) he
  rw [(encReloc_decodes bits accBase addBase (offset + i * N) addend hv hxi hy).1,
    (encReloc_decodes bits accBase addBase (offset + j * N) addend hv hxj hy).1] at hd
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (Nat.add_left_cancel hd)

/-- The implemented final-word wrap is a translation modulo the word size and stays injective. -/
theorem relocAdder_coset_injOn (bits cm N offset addend accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : offset < N) (hadd : addend < N) :
    Set.InjOn (fun j ↦ FormalRV.Arithmetic.Gate.applyNat
        (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
        (encReloc bits accBase addBase (offset + j * N) addend))
      (Finset.range (2 ^ cm) : Set Nat) := by
  intro i hi j hj he
  have hNq : N ≤ 2 ^ bits := by nlinarith [Nat.two_pow_pos cm]
  have hy := lt_of_lt_of_le hadd hNq
  have hread (k : Nat) (hk : k ∈ Finset.range (2 ^ cm)) :
      FormalRV.Arithmetic.decodeReg (fun w ↦ accBase + w) bits
        (FormalRV.Arithmetic.Gate.applyNat
          (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
          (encReloc bits accBase addBase (offset + k * N) addend)) =
        (offset + k * N + addend) % 2 ^ bits := by
    have hdec := encReloc_decodes bits accBase addBase (offset + k * N) addend hv
      (coset_term_lt bits cm N offset k hfit hoff (Finset.mem_range.mp hk)) hy
    have hsum := FormalRV.Arithmetic.relocated_sumCorrect bits accBase addBase
      (encReloc bits accBase addBase (offset + k * N) addend) hv
      (encReloc_carry bits accBase addBase (offset + k * N) addend hv)
    simpa only [hdec.1, hdec.2] using! hsum
  have hd := congrArg (FormalRV.Arithmetic.decodeReg (fun k ↦ accBase + k) bits) he
  rw [hread i hi, hread j hj] at hd
  have hm := Nat.ModEq.add_right_cancel' addend hd
  change (offset + i * N) % 2 ^ bits = (offset + j * N) % 2 ^ bits at hm
  rw [Nat.mod_eq_of_lt (coset_term_lt bits cm N offset i hfit hoff (Finset.mem_range.mp hi)),
    Nat.mod_eq_of_lt (coset_term_lt bits cm N offset j hfit hoff (Finset.mem_range.mp hj))] at hm
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (Nat.add_left_cancel hm)

private theorem labelled_range_image_card {α β : Type*} (labels : Finset α)
    (state : α → Nat → β) (L : Nat)
    (hinj : ∀ a ∈ labels, Set.InjOn (state a) (Finset.range L : Set Nat)) :
    (labels.biUnion fun a ↦ (Finset.range L).image (fun j ↦ (a, state a j))).card =
      labels.card * L := by
  have hdisj : (labels : Set α).PairwiseDisjoint
      (fun a ↦ (Finset.range L).image (fun j ↦ (a, state a j))) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz'
    exact hab (congrArg Prod.fst (hi.trans hj.symm))
  rw [Finset.card_biUnion hdisj]
  calc
    _ = ∑ a ∈ labels, L := by
      apply Finset.sum_congr rfl
      intro a ha
      calc
        _ = (Finset.range L).card := Finset.card_image_iff.mpr (by
          intro i hi j hj he
          exact hinj a ha hi hj (congrArg Prod.snd he))
        _ = L := Finset.card_range L
    _ = labels.card * L := by simp

/-- Disjoint spectator labels contain exactly `R*2^cm` input basis representatives. -/
theorem labelled_coset_support_card {α : Type*} (labels : Finset α)
    (offset addend : α → Nat) (bits cm N accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : ∀ a ∈ labels, offset a < N) (hadd : ∀ a ∈ labels, addend a < N) :
    (labels.biUnion fun a ↦ (Finset.range (2 ^ cm)).image
      (fun j ↦ (a, encReloc bits accBase addBase (offset a + j * N) (addend a)))).card =
        labels.card * 2 ^ cm := by
  exact labelled_range_image_card labels _ _ fun a ha ↦
    encReloc_coset_injOn bits cm N (offset a) (addend a) accBase addBase hv hfit
      (hoff a ha) (hadd a ha)

/-- Actual addition preserves that support cardinality, even when its last word wraps. -/
theorem labelled_relocAdder_support_card {α : Type*} (labels : Finset α)
    (offset addend : α → Nat) (bits cm N accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : ∀ a ∈ labels, offset a < N) (hadd : ∀ a ∈ labels, addend a < N) :
    (labels.biUnion fun a ↦ (Finset.range (2 ^ cm)).image (fun j ↦
      (a, FormalRV.Arithmetic.Gate.applyNat
        (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
        (encReloc bits accBase addBase (offset a + j * N) (addend a))))).card =
        labels.card * 2 ^ cm := by
  exact labelled_range_image_card labels _ _ fun a ha ↦
    relocAdder_coset_injOn bits cm N (offset a) (addend a) accBase addBase hv hfit
      (hoff a ha) (hadd a ha)

#verify_clean coset_support_symmDiff_subset
#verify_clean coset_support_symmDiff_card_le_two
#verify_clean relocAdder_support_symmDiff_card_le_two
#verify_clean card_symmDiff_biUnion_le_sum
#verify_clean labelled_relocAdder_support_card_le
#verify_clean encReloc_coset_injOn
#verify_clean relocAdder_coset_injOn
#verify_clean labelled_coset_support_card
#verify_clean labelled_relocAdder_support_card

end FormalRV.QParamSpec.BasisCosetSupport
