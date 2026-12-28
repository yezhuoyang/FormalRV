import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoarePassResidue
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedNormalization
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPassError

/-!
# Support comparison across complete source arithmetic passes

This module compares supports across complete source arithmetic passes. The pass acts as a finite
permutation derived from its proved action (`passPermutation`, `passPermutation_basis`), the
endpoint references come from the modular table equations, and discrepancies accumulate as finite
counts before any norm or probability estimate (`pass_image_discrepancy`). The two passes have at
most four endpoint discrepancies per source window and spectator label
(`two_pass_support_discrepancy`), so the first pass's error is carried through the second as a
support count, not as a vector norm.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareModExpSupport

open scoped BigOperators symmDiff Classical
open FormalRV.Core FormalRV.Arithmetic
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPermutationOverlap
open HoareLoadedArithmetic (loadedAddAction)
open FormalRV.Audit.SharedGadgets.HoareLoadedSupport
  FormalRV.Audit.SharedGadgets.HoareLoadedNormalization
  FormalRV.Audit.SharedGadgets.HoareLoadedPassError FormalRV.Audit.SharedGadgets.HoarePassResidue
open FormalRV.Audit.SharedGadgets.HoareModularTableValue

/-- Congruence for the existing complete physical pass, including arbitrary
assignments outside the finite device. -/
theorem pass_index_congr (dim we wm bits es src rb count : Nat)
    (off : Nat → Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : src + count * wm ≤ dim) (hR : rb + bits ≤ dim)
    (f g : Nat → Bool) (hfg : funbool_to_nat dim f = funbool_to_nat dim g) :
    funbool_to_nat dim ((List.range count).foldl
      (fun h j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T h) f) =
    funbool_to_nat dim ((List.range count).foldl
      (fun h j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T h) g) := by
  induction count with
  | zero => exact hfg
  | succ count ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply loaded_index_congr dim we wm bits es (src + count * wm) rb (off count) T hE
      (by simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hS) hR
    exact ih (by nlinarith)

/-- The complete pass acts as a finite permutation, derived from its proved
physical injection. No new arithmetic or circuit semantics is introduced. -/
noncomputable def passPermutation (dim we wm bits es src rb count : Nat)
    (off : Nat → Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : src + count * wm ≤ dim) (hR : rb + bits ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + bits))
    (hs : ∀ j < count, ∀ i < wm,
      ¬ (rb ≤ src + j * wm + i ∧ src + j * wm + i < rb + bits)) :
    Equiv.Perm (Fin (2 ^ dim)) := by
  let index := fun i : Fin (2 ^ dim) ↦
    (⟨funbool_to_nat dim ((List.range count).foldl
      (fun h j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T h)
      (nat_to_funbool dim i.val)), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))
  have hi : Function.Injective index := by
    intro a b hab
    have h := loaded_fold_index_injective dim we wm bits es src rb count off T
      hE hS hR he hs count le_rfl _ _ (congrArg Fin.val hab)
    rw [funbool_to_nat_nat_to_funbool dim a.val a.isLt,
      funbool_to_nat_nat_to_funbool dim b.val b.isLt] at h
    exact Fin.ext h
  exact Equiv.ofBijective index ⟨hi, Finite.surjective_of_injective hi⟩

/-- The finite permutation agrees with the actual source pass on every basis
assignment, not only canonical representatives of physical indices. -/
theorem passPermutation_basis (dim we wm bits es src rb count : Nat)
    (off : Nat → Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : src + count * wm ≤ dim) (hR : rb + bits ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + bits))
    (hs : ∀ j < count, ∀ i < wm,
      ¬ (rb ≤ src + j * wm + i ∧ src + j * wm + i < rb + bits)) (f : Nat → Bool) :
    passPermutation dim we wm bits es src rb count off T hE hS hR he hs
        ⟨funbool_to_nat dim f, funbool_to_nat_lt dim _⟩ =
      ⟨funbool_to_nat dim ((List.range count).foldl
        (fun h j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T h) f),
        funbool_to_nat_lt dim _⟩ := by
  apply Fin.ext
  apply pass_index_congr dim we wm bits es src rb count off T hE hS hR
  exact funbool_to_nat_nat_to_funbool dim _ (funbool_to_nat_lt dim f)

/-- The complete source pass comparison can be used on a permuted input support.
Its local error still comes from the proved actual table-add boundary counts. -/
theorem pass_image_discrepancy {α : Type*} [Fintype α]
    (dim we wm bits cm N es src rb count : Nat) (off : Nat → Nat) (T : Nat → Nat)
    (bg : α → Nat → Bool) (offset : α → Nat)
    (hE : es + we ≤ dim) (hS : src + count * wm ≤ dim) (hR : rb + bits ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + bits))
    (hs : ∀ j < count, ∀ i < wm,
      ¬ (rb ≤ src + j * wm + i ∧ src + j * wm + i < rb + bits))
    (hN : 0 < N) (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hoff : ∀ a, offset a < N)
    (hadd : ∀ j < count, ∀ a,
      T (off j + (decodeReg (fun i ↦ es + i) we (bg a) +
        2 ^ we * decodeReg (fun i ↦ src + j * wm + i) wm (bg a))) < N) :
    ((bandCosetSupport dim bits cm N rb Finset.univ bg offset).image
        (passPermutation dim we wm bits es src rb count off T hE hS hR he hs) ∆
      bandCosetSupport dim bits cm N rb Finset.univ bg
        (passResidue we wm N es src off T bg offset count)).card ≤
      2 * count * Fintype.card α := by
  have h := pass_support_discrepancy dim we wm bits cm N es src rb count off T bg offset
    hE hS hR he hs hN hcap hoff hadd count le_rfl
  simpa only [bandCosetSupport_eq_image, Finset.image_image, Function.comp_def,
    passPermutation_basis, passBasis] using h

/-- The two actual passes have at most four endpoint discrepancies per source
window and spectator label. In particular, the first pass's error is transported
through the second pass as a support count, not as a vector norm. -/
theorem two_pass_support_discrepancy
    (dim bits cm N g gInv we wm nA count m windows tSize es sourceBase targetBase EW expBits : Nat)
    (T : Nat → Nat) (bg : Nat → Bool) (exponent residue : Fin (2 ^ expBits) → Nat)
    (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase)
    (hbits : 0 < bits) (hN : 0 < N) (hInv : (g * gInv) % N = 1 % N)
    (he : ∀ e, exponent e < 2 ^ we) (hr : ∀ e, residue e < N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hE : es + we ≤ dim) (hS : sourceBase + windows * wm ≤ dim)
    (hT : targetBase + windows * wm ≤ dim)
    (hsource : sourceBase + bits ≤ dim) (htarget : targetBase + bits ≤ dim)
    (heS : ∀ i < we, ¬ (sourceBase ≤ es + i ∧ es + i < sourceBase + bits))
    (heT : ∀ i < we, ¬ (targetBase ≤ es + i ∧ es + i < targetBase + bits))
    (hsT : ∀ j < windows, ∀ i < wm,
      ¬ (targetBase ≤ sourceBase + j * wm + i ∧
        sourceBase + j * wm + i < targetBase + bits))
    (htS : ∀ j < windows, ∀ i < wm,
      ¬ (sourceBase ≤ targetBase + j * wm + i ∧
        targetBase + j * wm + i < sourceBase + bits))
    (htable : ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA count m pass k a) :
    let product := fun e ↦ factorN N g gInv we nA count m (exponent e) * residue e % N
    let bgFirst := fun a : Fin (2 ^ expBits) × Fin (2 ^ cm) ↦
      writeBits (strideWires sourceBase 1 bits) (residue a.1 + a.2.val * N)
        (writeBits (strideWires EW 1 expBits) a.1.val bg)
    let bgSecond := fun a : Fin (2 ^ expBits) × Fin (2 ^ cm) ↦
      writeBits (strideWires targetBase 1 bits) (product a.1 + a.2.val * N)
        (writeBits (strideWires EW 1 expBits) a.1.val bg)
    (∀ a i, i < we → bgFirst a (es + i) = (exponent a.1).testBit i) →
    (∀ a i, i < we → bgSecond a (es + i) = (exponent a.1).testBit i) →
    (∀ a i, i < windows * wm → bgFirst a (sourceBase + i) =
      (residue a.1 + a.2.val * N).testBit i) →
    (∀ a i, i < windows * wm → bgSecond a (targetBase + i) =
      (product a.1 + a.2.val * N).testBit i) →
    let initial := twoCosetBasis bits cm N sourceBase targetBase EW expBits bg residue (fun _ ↦ 0)
    let actual := fun a ↦ (List.range windows).foldl
      (fun f k ↦ loadedAddAction we wm bits es (targetBase + k * wm) sourceBase
        (((2 * m + 1) * windows + k) * tSize) T f)
      ((List.range windows).foldl
        (fun f k ↦ loadedAddAction we wm bits es (sourceBase + k * wm) targetBase
          (((2 * m + 0) * windows + k) * tSize) T f) (initial a))
    let ideal := twoCosetBasis bits cm N targetBase sourceBase EW expBits bg product (fun _ ↦ 0)
    ((Finset.univ.image fun a ↦
        (⟨funbool_to_nat dim (actual a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
      (Finset.univ.image fun a ↦
        (⟨funbool_to_nat dim (ideal a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim)))).card ≤
      4 * windows * (2 ^ expBits * 2 ^ cm) := by
  intro product bgFirst bgSecond hEFirst hESecond hSFirst hSSecond initial actual ideal
  let off := fun pass k ↦ ((2 * m + pass) * windows + k) * tSize
  let p0 := passPermutation dim we wm bits es sourceBase targetBase windows (off 0) T
    hE hS htarget heT hsT
  let p1 := passPermutation dim we wm bits es targetBase sourceBase windows (off 1) T
    hE hT hsource heS htS
  let S0 := bandCosetSupport dim bits cm N targetBase Finset.univ bgFirst (fun _ ↦ 0)
  let S1 := bandCosetSupport dim bits cm N targetBase Finset.univ bgFirst
    (fun a ↦ product a.1)
  let I1 := bandCosetSupport dim bits cm N sourceBase Finset.univ bgSecond
    (fun a ↦ residue a.1)
  let S2 := bandCosetSupport dim bits cm N sourceBase Finset.univ bgSecond (fun _ ↦ 0)
  obtain ⟨hf, hs⟩ := two_pass_residue_end bits cm N g gInv we wm nA count m windows tSize
    es sourceBase targetBase T bgFirst bgSecond (fun a ↦ exponent a.1) (fun a ↦ residue a.1)
    (fun a ↦ a.2.val) (fun a ↦ a.2.val) hbits hN hInv (fun a ↦ he a.1) (fun a ↦ hr a.1)
    (fun a ↦ a.2.isLt) (fun a ↦ a.2.isLt) hcap hcover hts
    hEFirst hESecond hSFirst hSSecond htable
  have h0 : (S0.image p0 ∆ S1).card ≤ 2 * windows * (2 ^ expBits * 2 ^ cm) := by
    have h := pass_image_discrepancy dim we wm bits cm N es sourceBase targetBase windows
      (off 0) T bgFirst (fun _ ↦ 0) hE hS htarget heT hsT hN hcap (fun _ ↦ hN)
      (fun k hk a ↦ source_loaded_addend_lt bits N g gInv we wm nA count m 0 windows
        tSize es sourceBase k T (bgFirst a) hN hk hts (htable 0 (by decide)))
    rw [hf] at h
    simpa only [S0, S1, p0, Fintype.card_prod, Fintype.card_fin] using h
  have h1 : (I1.image p1 ∆ S2).card ≤ 2 * windows * (2 ^ expBits * 2 ^ cm) := by
    have h := pass_image_discrepancy dim we wm bits cm N es targetBase sourceBase windows
      (off 1) T bgSecond (fun a ↦ residue a.1) hE hT hsource heS htS hN hcap
      (fun a ↦ hr a.1)
      (fun k hk a ↦ source_loaded_addend_lt bits N g gInv we wm nA count m 1 windows
        tSize es targetBase k T (bgSecond a) hN hk hts (htable 1 (by decide)))
    rw [hs] at h
    simpa only [I1, S2, p1, Fintype.card_prod, Fintype.card_fin] using h
  have hrole : S1 = I1 := by
    simpa only [S1, I1, bandCosetSupport_eq_image, twoCosetBasis, bgFirst, bgSecond] using
      two_coset_roles_support dim bits cm N sourceBase targetBase EW expBits bg
        residue product hsep
  have hactual : (Finset.univ.image fun a ↦
      (⟨funbool_to_nat dim (actual a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) =
      (S0.image p0).image p1 := by
    simp only [S0, bandCosetSupport_eq_image, Finset.image_image, Function.comp_def,
      p0, p1, passPermutation_basis, actual, initial, twoCosetBasis, bgFirst, off]
  have hideal : (Finset.univ.image fun a ↦
      (⟨funbool_to_nat dim (ideal a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) = S2 := by
    simp only [S2, bandCosetSupport_eq_image, ideal, twoCosetBasis, bgSecond]
  rw [hactual, hideal]
  calc
    ((S0.image p0).image p1 ∆ S2).card ≤
        ((S0.image p0).image p1 ∆ S1.image p1).card + (S1.image p1 ∆ S2).card :=
      card_symmDiff_triangle _ _ _
    _ = (S0.image p0 ∆ S1).card + (I1.image p1 ∆ S2).card := by
      rw [card_symmDiff_image_perm, hrole]
    _ ≤ 2 * windows * (2 ^ expBits * 2 ^ cm) +
        2 * windows * (2 ^ expBits * 2 ^ cm) := Nat.add_le_add h0 h1
    _ = 4 * windows * (2 ^ expBits * 2 ^ cm) := by ring

#verify_clean pass_index_congr
#verify_clean passPermutation
#verify_clean passPermutation_basis
#verify_clean pass_image_discrepancy
#verify_clean two_pass_support_discrepancy

end FormalRV.Audit.SharedGadgets.HoareModExpSupport
