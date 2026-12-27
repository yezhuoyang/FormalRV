import FormalRV.Compile.Injection.Canonical.CanonicalInjectionRelations

/-!
# Compatible Pauli axes for the canonical source product

This module defines `Compatible`, the factorwise Pauli contract that allows repeated equal axes on one wire,
and proves it is implied by distinct wires (`of_distinct`) and preserved by sublists and injective relabeling
(`subset`, `map`). For compatible words the actual ordered product of the padded factors (`factor`) is
involutive and Hermitian (`square`, `hermitian`, `laws`), including complete cancellation to the identity, and
`joint` combines these laws with a fresh helper wire.
-/

namespace FormalRV.Compile.CanonicalCompatibleAxes

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PPM.Prog
open CanonicalSourceExecution
open CanonicalInjectionAxes (localAxis logical_word)

def Compatible {ι : Type*} (words : List (PKind × ι)) : Prop :=
  ∀ a ∈ words, ∀ b ∈ words, a.2 = b.2 → a.1 = b.1

theorem of_distinct {ι : Type*} {words : List (PKind × ι)}
    (h : (words.map Prod.snd).Nodup) : Compatible words := by
  intro a ha b hb he
  exact congrArg Prod.fst (List.inj_on_of_nodup_map h ha hb he)

theorem subset {ι : Type*} {xs ys : List (PKind × ι)} (h : Compatible ys)
    (sub : ∀ x ∈ xs, x ∈ ys) : Compatible xs :=
  fun a ha b hb ↦ h a (sub a ha) b (sub b hb)

theorem map {ι κ : Type*} {words : List (PKind × ι)} (h : Compatible words)
    (f : ι → κ) (injective : Function.Injective f) :
    Compatible (words.map fun w ↦ (w.1, f w.2)) := by
  intro a ha b hb he
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
  exact h a ha' b hb' (injective he)

noncomputable def factor (width : Nat) (w : Word) :=
  SignedPauliMatrix.signedMatrix width (ExactCodeEncoder.logicalWord width w.1 w.2)

theorem singleton (width : Nat) (w : Word) : product width [w] = factor width w := by
  simp [product, factor]

theorem factor_commutes (width : Nat) (a b : Word) (ha : a.2 < width) (hb : b.2 < width)
    (same : a.2 = b.2 → a.1 = b.1) :
    factor width a * factor width b = factor width b * factor width a := by
  by_cases he : a.2 = b.2
  · have hab : a = b := Prod.ext (same he) he
    rw [hab]
  · have hc := CanonicalInjectionRelations.commutes width [a]
      (by simpa using! ha) ⟨b.2, hb⟩ (by simpa using! he) (localAxis b.1)
    rw [singleton] at hc
    simpa only [factor, ← logical_word width ⟨b.2, hb⟩ b.1] using! hc

theorem factor_product (width : Nat) (a : Word) (words : List Word) (ha : a.2 < width)
    (bounds : ∀ w ∈ words, w.2 < width)
    (same : ∀ b ∈ words, a.2 = b.2 → a.1 = b.1) :
    factor width a * product width words = product width words * factor width a := by
  induction words with
  | nil => simp [product]
  | cons b bs ih =>
    have hb := bounds b (by simp)
    have ht := ih (fun w hw ↦ bounds w (by simp [hw])) (fun w hw ↦ same w (by simp [hw]))
    change factor width a * (factor width b * product width bs) =
      (factor width b * product width bs) * factor width a
    rw [← Matrix.mul_assoc, factor_commutes width a b ha hb (same b (by simp)),
      Matrix.mul_assoc, ht, ← Matrix.mul_assoc]

theorem laws (width : Nat) (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (compatible : Compatible words) :
    product width words * product width words = 1 ∧
      (product width words).conjTranspose = product width words := by
  induction words with
  | nil => simp [product]
  | cons a as ih =>
    have ha := bounds a (by simp)
    have hb : ∀ w ∈ as, w.2 < width := fun w hw ↦ bounds w (by simp [hw])
    have ht := ih hb (subset compatible (by intro w hw; simp [hw]))
    have hs := CanonicalInjectionRelations.square width [a] (by simpa using! ha) (by simp)
    have hh := CanonicalInjectionRelations.hermitian width [a] (by simpa using! ha) (by simp)
    rw [singleton] at hs hh
    have hc := factor_product width a as ha hb (fun b h ↦ compatible a (by simp) b (by simp [h]))
    change (factor width a * product width as) * (factor width a * product width as) = 1 ∧
      (factor width a * product width as).conjTranspose = factor width a * product width as
    constructor
    · calc
        _ = (factor width a * factor width a) * (product width as * product width as) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (product width as), ← hc]
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hs, ht.1, Matrix.one_mul]
    · rw [Matrix.conjTranspose_mul, ht.2, hh, hc]

theorem square (width : Nat) (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (compatible : Compatible words) : product width words * product width words = 1 :=
  (laws width words bounds compatible).1

theorem hermitian (width : Nat) (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (compatible : Compatible words) : (product width words).conjTranspose = product width words :=
  (laws width words bounds compatible).2

theorem joint (width : Nat) (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (compatible : Compatible words) (helper : Fin width)
    (fresh : ∀ w ∈ words, w.2 ≠ helper.val) :
    let C := product width words
    let J := C * pad_u width (width - helper.val - 1) σz
    let B := pad_u width (width - helper.val - 1) σx
    J * J = 1 ∧ J * B = -(B * J) ∧ C * J = J * C ∧
      J.conjTranspose = J ∧ B.conjTranspose = B := by
  dsimp only
  have hh : width - helper.val - 1 < width := by have h := helper.isLt; omega
  have hc := CanonicalInjectionRelations.commutes width words bounds helper fresh
  have hs := square width words bounds compatible
  have relations := GenericQuarterChannel.physical_relations hh (product width words) hs hc
  rw [hc σz]
  refine ⟨relations.1, relations.2.1, relations.2.2.1, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hermitian width words bounds compatible, pad_u_conjTranspose]
    have hz : σz.conjTranspose = σz := by
      simpa using! PauliProductResources.pauliMatrix_adjoint PKind.z
    rw [hz, hc σz]
  · rw [pad_u_conjTranspose]
    congr 1
    exact PauliProductResources.pauliMatrix_adjoint PKind.x

#verify_clean of_distinct
#verify_clean subset
#verify_clean map
#verify_clean singleton
#verify_clean factor_commutes
#verify_clean factor_product
#verify_clean laws
#verify_clean square
#verify_clean hermitian
#verify_clean joint

end FormalRV.Compile.CanonicalCompatibleAxes
