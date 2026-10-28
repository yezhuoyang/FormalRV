import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedNormalization
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap

/-!
# Support error of one loaded arithmetic pass

One loaded arithmetic pass acts by the same ascending fold as `HoareLoadedLoop`. This module defines its
reference residue `passResidue` and basis `passBasis`, which keep the complete source coset word while
reducing the target prefix sum modulo `N`, and proves that the physical pass differs from that reference
support in a bounded number of places (`pass_support_discrepancy`). The error is derived from the
loaded permutations (`loaded_fold_index_injective`) and boundary counts, not supplied as a premise.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedPassError

open scoped BigOperators symmDiff Classical
open FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisPermutationOverlap
open FormalRV.QParamSpec.BasisUniformSupport
open FormalRV.Audit.GidneyEkera2021.HoareLoadedArithmetic (loadedAddAction)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedSupport
open FormalRV.Audit.GidneyEkera2021.HoareLoadedNormalization

/-- The exact source-window prefix sum, evaluated on the preserved surrounding
assignment. In particular, the full source coset representative is retained. -/
def passResidue {α : Type*} (we wm N es src : Nat) (off : Nat → Nat) (T : Nat → Nat)
    (bg : α → Nat → Bool) (offset : α → Nat) (k : Nat) (a : α) : Nat :=
  (offset a + ∑ j ∈ Finset.range k,
    T (off j + (decodeReg (fun i ↦ es + i) we (bg a) +
      2 ^ we * decodeReg (fun i ↦ src + j * wm + i) wm (bg a)))) % N

/-- This names the existing loaded-cell fold on each initial coset representative;
it does not define a new circuit or evaluation relation. -/
def passBasis {α : Type*} (we wm bits cm N es src rb : Nat)
    (off : Nat → Nat) (T : Nat → Nat) (bg : α → Nat → Bool) (offset : α → Nat)
    (k : Nat) (a : α × Fin (2 ^ cm)) : Nat → Bool :=
  (List.range k).foldl
    (fun f j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T f)
    (writeBits (strideWires rb 1 bits) (offset a.1 + a.2.val * N) (bg a.1))

/-- The next reference residue adds exactly the next table entry modulo N. -/
theorem passResidue_succ {α : Type*} (we wm N es src : Nat)
    (off : Nat → Nat) (T : Nat → Nat) (bg : α → Nat → Bool) (offset : α → Nat)
    (k : Nat) :
    passResidue we wm N es src off T bg offset (k + 1) = fun a ↦
      (passResidue we wm N es src off T bg offset k a +
        T (off k + (decodeReg (fun i ↦ es + i) we (bg a) +
          2 ^ we * decodeReg (fun i ↦ src + k * wm + i) wm (bg a)))) % N := by
  funext a
  simp only [passResidue, Finset.sum_range_succ, Nat.mod_add_mod, Nat.add_assoc]

/-- The actual loaded fold is injective on physical input indices throughout the
pass, using the already proved permutation of each concrete source window. -/
theorem loaded_fold_index_injective (dim we wm bits es src rb count : Nat)
    (off : Nat → Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : src + count * wm ≤ dim) (hR : rb + bits ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + bits))
    (hs : ∀ j < count, ∀ i < wm,
      ¬ (rb ≤ src + j * wm + i ∧ src + j * wm + i < rb + bits)) :
    ∀ k ≤ count, ∀ f g : Nat → Bool,
      funbool_to_nat dim ((List.range k).foldl
        (fun h j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T h) f) =
      funbool_to_nat dim ((List.range k).foldl
        (fun h j ↦ loadedAddAction we wm bits es (src + j * wm) rb (off j) T h) g) →
      funbool_to_nat dim f = funbool_to_nat dim g := by
  intro k
  induction k with
  | zero => intro _ f g h; exact h
  | succ k ih =>
    intro hk f g hab
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hab
    apply ih (by omega) f g
    exact loaded_index_injective dim we wm bits es (src + k * wm) rb (off k) T hE
      (by
        have hmul := Nat.mul_le_mul_right wm (show k + 1 ≤ count by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hmul
        omega)
      hR he (hs k (by omega)) _ _ hab

/-- The complete physical pass differs from its reduced-prefix reference support
in at most two entries per window and spectator label. Every step is discharged
by the actual loaded-cell theorem. -/
theorem pass_support_discrepancy {α : Type*} [Fintype α]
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
    ∀ k ≤ count,
      (Finset.univ.image (fun a ↦
          (⟨funbool_to_nat dim (passBasis we wm bits cm N es src rb off T bg offset k a),
            funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
        bandCosetSupport dim bits cm N rb Finset.univ bg
          (passResidue we wm N es src off T bg offset k)).card ≤
        2 * k * Fintype.card α := by
  let physical := fun k ↦ Finset.univ.image (fun a ↦
    (⟨funbool_to_nat dim (passBasis we wm bits cm N es src rb off T bg offset k a),
      funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim)))
  let ideal := fun k ↦ bandCosetSupport dim bits cm N rb Finset.univ bg
    (passResidue we wm N es src off T bg offset k)
  change ∀ k ≤ count, (physical k ∆ ideal k).card ≤ _
  have hzero : physical 0 = ideal 0 := by
    have hz : passResidue we wm N es src off T bg offset 0 = offset := by
      funext a
      simp [passResidue, Nat.mod_eq_of_lt (hoff a)]
    simp only [physical, ideal, hz, passBasis, List.range_zero, List.foldl_nil,
      bandCosetSupport_eq_image]
  intro k
  induction k with
  | zero => intro _; simp [hzero]
  | succ k ih =>
    intro hk
    have hk' : k < count := by omega
    have hsk : src + k * wm + wm ≤ dim := by
      have hmul := Nat.mul_le_mul_right wm (show k + 1 ≤ count by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hmul
      omega
    let p := loadedPermutation dim we wm bits es (src + k * wm) rb (off k) T
      hE hsk hR he (hs k hk')
    have hp : physical (k + 1) = (physical k).image p := by
      simp only [physical, Finset.image_image, Function.comp_def, p,
        loadedPermutation_basis, passBasis, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    have hi : ((ideal k).image p ∆ ideal (k + 1)).card ≤ 2 * Fintype.card α := by
      have h := loaded_labelled_support_card_le dim we wm bits cm N es (src + k * wm)
        rb (off k) T hE hsk hR he (hs k hk') Finset.univ bg
        (passResidue we wm N es src off T bg offset k) hcap
        (fun a _ ↦ Nat.mod_lt _ hN) (fun a _ ↦ hadd k hk' a)
      simpa only [ideal, p, passResidue_succ, Finset.card_univ] using h
    calc
      (physical (k + 1) ∆ ideal (k + 1)).card ≤
          (physical (k + 1) ∆ (ideal k).image p).card +
            ((ideal k).image p ∆ ideal (k + 1)).card := card_symmDiff_triangle _ _ _
      _ = (physical k ∆ ideal k).card + ((ideal k).image p ∆ ideal (k + 1)).card := by
        rw [hp, card_symmDiff_image_perm]
      _ ≤ 2 * k * Fintype.card α + 2 * Fintype.card α :=
        Nat.add_le_add (ih (by omega)) hi
      _ = 2 * (k + 1) * Fintype.card α := by ring

/-- The physical decoder prefix is the explicit table-window sum once the source
word (including its declared zero padding) and exponent window are pinned. -/
theorem passResidue_eq_windows {α : Type*} (we wm N es src count : Nat)
    (off : Nat → Nat) (T : Nat → Nat) (bg : α → Nat → Bool) (offset : α → Nat)
    (exponent sourceWord : α → Nat)
    (he : ∀ a, exponent a < 2 ^ we)
    (heb : ∀ a i, i < we → bg a (es + i) = (exponent a).testBit i)
    (hsb : ∀ a i, i < count * wm → bg a (src + i) = (sourceWord a).testBit i) :
    ∀ k ≤ count, passResidue we wm N es src off T bg offset k = fun a ↦
      (offset a + ∑ j ∈ Finset.range k,
        T (off j + exponent a + 2 ^ we * ((sourceWord a >>> (j * wm)) % 2 ^ wm))) % N := by
  intro k hk
  funext a
  unfold passResidue
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := Finset.mem_range.mp hj
  have hde : decodeReg (fun i ↦ es + i) we (bg a) = exponent a := by
    rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ _ _ _ (heb a), Nat.mod_eq_of_lt (he a)]
  rw [hde, FormalRV.Audit.GidneyEkera2021.HoareLoadedLoop.decoded_window_of_word
    wm src j (sourceWord a) (bg a) (by
      intro i hi
      apply hsb a i
      exact hi.trans_le (Nat.mul_le_mul_right wm (by omega))), Nat.add_assoc]

#verify_clean passResidue_succ
#verify_clean loaded_fold_index_injective
#verify_clean pass_support_discrepancy
#verify_clean passResidue_eq_windows

end FormalRV.Audit.GidneyEkera2021.HoareLoadedPassError
