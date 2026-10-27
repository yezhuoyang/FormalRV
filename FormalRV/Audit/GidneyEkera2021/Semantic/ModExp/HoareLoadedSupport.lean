import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareLoadedLoop
import FormalRV.QParamSpec.Basis.Coset.CosetSupport
import FormalRV.QParamSpec.Basis.Coset.CosetReadout

/-!
# Physical-basis support of the loaded lookup/add action

This module proves finite physical-basis support facts for the loaded lookup/add action. The permutation
`loadedPermutation` is derived from that action on physical basis indices (`loaded_index_injective`,
`loadedPermutation_basis`) and introduces no other gate, state or program semantics. It bounds the
labelled support of a coset family under the action (`loaded_coset_support_card_le_two`,
`loaded_labelled_support_card_le`) and describes it as an image (`bandCosetSupport_eq_image`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedSupport

open scoped BigOperators symmDiff Classical
open FormalRV.Framework
open FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.QParamSpec.BasisCosetSupport
open FormalRV.Audit.GidneyEkera2021.HoareLoadedArithmetic (loadedAddAction)
open FormalRV.Audit.GidneyEkera2021.HoareLoadedLoop (loaded_decode_off loaded_decode_target)

/-- The maintained loaded action depends only on the physical on-device basis index. -/
theorem loaded_index_congr (dim we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : ss + wm ≤ dim) (hR : rb + n ≤ dim)
    (f g : Nat → Bool) (hfg : funbool_to_nat dim f = funbool_to_nat dim g) :
    funbool_to_nat dim (loadedAddAction we wm n es ss rb tOff T f) =
      funbool_to_nat dim (loadedAddAction we wm n es ss rb tOff T g) := by
  have hb := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim f g hfg
  have hd (base len : Nat) (hfit : base + len ≤ dim) :
      decodeReg (fun i ↦ base + i) len f = decodeReg (fun i ↦ base + i) len g := by
    apply decodeReg_congr
    intro i hi
    exact hb (base + i) (by omega)
  apply funbool_to_nat_congr
  intro q hq
  unfold loadedAddAction
  rw [hd es we hE, hd ss wm hS, hd rb n hR]
  by_cases ht : rb ≤ q ∧ q < rb + n
  · rw [if_pos ht, if_pos ht]
  · rw [if_neg ht, if_neg ht, hb q hq]

/-- Source bands disjoint from the target make the loaded physical action injective.
The proof cancels the same modular translation after reading its preserved address. -/
theorem loaded_index_injective (dim we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : ss + wm ≤ dim) (hR : rb + n ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + n))
    (hs : ∀ i < wm, ¬ (rb ≤ ss + i ∧ ss + i < rb + n))
    (f g : Nat → Bool)
    (hfg : funbool_to_nat dim (loadedAddAction we wm n es ss rb tOff T f) =
      funbool_to_nat dim (loadedAddAction we wm n es ss rb tOff T g)) :
    funbool_to_nat dim f = funbool_to_nat dim g := by
  have hb := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ hfg
  have hd (base len : Nat) (hfit : base + len ≤ dim) :
      decodeReg (fun i ↦ base + i) len (loadedAddAction we wm n es ss rb tOff T f) =
        decodeReg (fun i ↦ base + i) len (loadedAddAction we wm n es ss rb tOff T g) := by
    apply decodeReg_congr
    intro i hi
    exact hb (base + i) (by omega)
  have hde := hd es we hE
  have hds := hd ss wm hS
  rw [loaded_decode_off we wm n es ss rb tOff es we T he,
    loaded_decode_off we wm n es ss rb tOff es we T he] at hde
  rw [loaded_decode_off we wm n es ss rb tOff ss wm T hs,
    loaded_decode_off we wm n es ss rb tOff ss wm T hs] at hds
  have hdr := hd rb n hR
  rw [loaded_decode_target, loaded_decode_target, hde, hds] at hdr
  have hr := Nat.ModEq.add_right_cancel'
    (T (tOff + (decodeReg (fun i ↦ es + i) we g +
      2 ^ we * decodeReg (fun i ↦ ss + i) wm g))) hdr
  change decodeReg (fun i ↦ rb + i) n f % 2 ^ n =
    decodeReg (fun i ↦ rb + i) n g % 2 ^ n at hr
  rw [Nat.mod_eq_of_lt (FormalRV.Arithmetic.decodeReg_lt_two_pow _ _ _),
    Nat.mod_eq_of_lt (FormalRV.Arithmetic.decodeReg_lt_two_pow _ _ _)] at hr
  apply funbool_to_nat_congr
  intro q hq
  by_cases ht : rb ≤ q ∧ q < rb + n
  · have hf := FormalRV.Arithmetic.decodeReg_testBit (fun i ↦ rb + i) n f (q - rb) (by omega)
    have hg := FormalRV.Arithmetic.decodeReg_testBit (fun i ↦ rb + i) n g (q - rb) (by omega)
    rw [hr] at hf
    simpa only [Nat.add_sub_of_le ht.1] using hf.symm.trans hg
  · have h := hb q hq
    simpa only [loadedAddAction, ht, if_false] using h

/-- The existing loaded action, represented on the framework's finite basis indices. -/
def loadedIndex (dim we wm n es ss rb tOff : Nat) (T : Nat → Nat) :
    Fin (2 ^ dim) → Fin (2 ^ dim) := fun i ↦
  ⟨funbool_to_nat dim (loadedAddAction we wm n es ss rb tOff T
    (nat_to_funbool dim i.val)), funbool_to_nat_lt dim _⟩

/-- On a finite device the proved injection is an actual permutation. -/
noncomputable def loadedPermutation (dim we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : ss + wm ≤ dim) (hR : rb + n ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + n))
    (hs : ∀ i < wm, ¬ (rb ≤ ss + i ∧ ss + i < rb + n)) :
    Equiv.Perm (Fin (2 ^ dim)) := by
  have hi : Function.Injective (loadedIndex dim we wm n es ss rb tOff T) := by
    intro a b hab
    have h := loaded_index_injective dim we wm n es ss rb tOff T hE hS hR he hs
      (nat_to_funbool dim a.val) (nat_to_funbool dim b.val) (congrArg Fin.val hab)
    rw [funbool_to_nat_nat_to_funbool dim a.val a.isLt,
      funbool_to_nat_nat_to_funbool dim b.val b.isLt] at h
    exact Fin.ext h
  exact Equiv.ofBijective (loadedIndex dim we wm n es ss rb tOff T)
    ⟨hi, Finite.surjective_of_injective hi⟩

/-- This permutation acts on every actual basis assignment as the proved loaded cell. -/
theorem loadedPermutation_basis (dim we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : ss + wm ≤ dim) (hR : rb + n ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + n))
    (hs : ∀ i < wm, ¬ (rb ≤ ss + i ∧ ss + i < rb + n)) (f : Nat → Bool) :
    loadedPermutation dim we wm n es ss rb tOff T hE hS hR he hs
        ⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ =
      ⟨funbool_to_nat dim (loadedAddAction we wm n es ss rb tOff T f),
        funbool_to_nat_lt dim _⟩ := by
  apply Fin.ext
  apply loaded_index_congr dim we wm n es ss rb tOff T hE hS hR
  exact funbool_to_nat_nat_to_funbool dim _ (funbool_to_nat_lt dim f)

/-- A target-band write exposes the exact table-selected modular translation.
The table address is read from the preserved surrounding assignment. -/
theorem loaded_write_target (we wm n es ss rb tOff : Nat) (T : Nat → Nat)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + n))
    (hs : ∀ i < wm, ¬ (rb ≤ ss + i ∧ ss + i < rb + n))
    (x : Nat) (bg : Nat → Bool) :
    loadedAddAction we wm n es ss rb tOff T (writeBits (strideWires rb 1 n) x bg) =
      writeBits (strideWires rb 1 n)
        ((x + T (tOff + (decodeReg (fun i ↦ es + i) we bg +
          2 ^ we * decodeReg (fun i ↦ ss + i) wm bg))) % 2 ^ n) bg := by
  have hd (base len : Nat)
      (hdisj : ∀ i < len, ¬ (rb ≤ base + i ∧ base + i < rb + n)) :
      decodeReg (fun i ↦ base + i) len (writeBits (strideWires rb 1 n) x bg) =
        decodeReg (fun i ↦ base + i) len bg := by
    apply decodeReg_congr
    intro i hi
    exact writeBits_stride_off rb 1 x n bg (base + i) (by
      intro k hk hh
      exact hdisj i hi (by omega))
  have hr : decodeReg (fun i ↦ rb + i) n (writeBits (strideWires rb 1 n) x bg) =
      x % 2 ^ n := by
    apply FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit
    intro i hi
    simpa only [Nat.one_mul] using writeBits_stride_at rb 1 x (by omega) n bg i hi
  funext q
  unfold loadedAddAction
  rw [hd es we he, hd ss wm hs, hr, Nat.mod_add_mod]
  by_cases ht : rb ≤ q ∧ q < rb + n
  · rw [if_pos ht]
    simpa only [Nat.one_mul, Nat.add_sub_of_le ht.1] using
      (writeBits_stride_at rb 1 _ (by omega) n bg (q - rb) (by omega)).symm
  · rw [if_neg ht, writeBits_stride_off rb 1 x n bg q (by
      intro k hk hh
      exact ht (by omega)),
      writeBits_stride_off rb 1 _ n bg q (by
        intro k hk hh
        exact ht (by omega))]

/-- A single loaded table addition has at most the two existing coset endpoints
as physical-basis discrepancies, on an arbitrary surrounding assignment. -/
theorem loaded_coset_support_card_le_two {β : Type*} [DecidableEq β]
    (embed : (Nat → Bool) → β) (we wm bits cm N es ss rb tOff offset : Nat)
    (T : Nat → Nat) (bg : Nat → Bool)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + bits))
    (hs : ∀ i < wm, ¬ (rb ≤ ss + i ∧ ss + i < rb + bits))
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N)
    (hadd : T (tOff + (decodeReg (fun i ↦ es + i) we bg +
      2 ^ we * decodeReg (fun i ↦ ss + i) wm bg)) < N) :
    ((Finset.range (2 ^ cm)).image (fun j ↦
        embed (loadedAddAction we wm bits es ss rb tOff T
          (writeBits (strideWires rb 1 bits) (offset + j * N) bg))) ∆
      (Finset.range (2 ^ cm)).image (fun j ↦
        embed (writeBits (strideWires rb 1 bits)
          ((offset + T (tOff + (decodeReg (fun i ↦ es + i) we bg +
            2 ^ we * decodeReg (fun i ↦ ss + i) wm bg))) % N + j * N) bg))).card ≤ 2 := by
  simp_rw [loaded_write_target we wm bits es ss rb tOff T he hs]
  exact coset_support_symmDiff_card_le_two
    (fun x ↦ embed (writeBits (strideWires rb 1 bits) x bg))
    bits cm N offset _ hcap hoff hadd

/-- The target coset support on actual global basis indices. Spectator labels may
include the exponent assignment and the independent source-register coset index. -/
noncomputable def bandCosetSupport {α : Type*} (dim bits cm N rb : Nat)
    (labels : Finset α) (bg : α → Nat → Bool) (offset : α → Nat) :
    Finset (Fin (2 ^ dim)) :=
  labels.biUnion fun a ↦ (Finset.range (2 ^ cm)).image fun j ↦
    ⟨funbool_to_nat dim (writeBits (strideWires rb 1 bits) (offset a + j * N) (bg a)),
      funbool_to_nat_lt dim _⟩

/-- The actual loaded-cell permutation changes at most two support entries for
each retained spectator label. The address uses the full physical source word. -/
theorem loaded_labelled_support_card_le {α : Type*}
    (dim we wm bits cm N es ss rb tOff : Nat) (T : Nat → Nat)
    (hE : es + we ≤ dim) (hS : ss + wm ≤ dim) (hR : rb + bits ≤ dim)
    (he : ∀ i < we, ¬ (rb ≤ es + i ∧ es + i < rb + bits))
    (hs : ∀ i < wm, ¬ (rb ≤ ss + i ∧ ss + i < rb + bits))
    (labels : Finset α) (bg : α → Nat → Bool) (offset : α → Nat)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : ∀ a ∈ labels, offset a < N)
    (hadd : ∀ a ∈ labels, T (tOff + (decodeReg (fun i ↦ es + i) we (bg a) +
      2 ^ we * decodeReg (fun i ↦ ss + i) wm (bg a))) < N) :
    ((bandCosetSupport dim bits cm N rb labels bg offset).image
        (loadedPermutation dim we wm bits es ss rb tOff T hE hS hR he hs) ∆
      bandCosetSupport dim bits cm N rb labels bg (fun a ↦
        (offset a + T (tOff + (decodeReg (fun i ↦ es + i) we (bg a) +
          2 ^ we * decodeReg (fun i ↦ ss + i) wm (bg a)))) % N)).card ≤
      2 * labels.card := by
  unfold bandCosetSupport
  rw [Finset.biUnion_image]
  simp only [Finset.image_image, Function.comp_def, loadedPermutation_basis]
  apply (card_symmDiff_biUnion_le_sum labels _ _).trans
  calc
    _ ≤ ∑ a ∈ labels, 2 := Finset.sum_le_sum fun a ha ↦
      loaded_coset_support_card_le_two
        (fun f ↦ (⟨funbool_to_nat dim f, funbool_to_nat_lt dim f⟩ : Fin (2 ^ dim)))
        we wm bits cm N es ss rb tOff (offset a) T (bg a) he hs hcap (hoff a ha) (hadd a ha)
    _ = 2 * labels.card := by simp [Nat.mul_comm]

/-- The physical embedding of two independent coset seeds stays injective even
when the target residue depends on the source seed during a partial window pass. -/
theorem two_coset_family_injective (dim bits cm N sourceBase targetBase EW expBits : Nat)
    (bg : Nat → Bool) (sourceResidue : Fin (2 ^ expBits) → Nat)
    (targetResidue : (Fin (2 ^ expBits) × Fin (2 ^ cm)) → Nat)
    (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase)
    (hSE : sourceBase + bits ≤ EW) (hTE : targetBase + bits ≤ EW)
    (hfit : EW + expBits ≤ dim) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hsource : ∀ e, sourceResidue e < N) (htarget : ∀ a, targetResidue a < N) :
    Function.Injective (fun a : (Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm) ↦
      (⟨funbool_to_nat dim
        (writeBits (strideWires targetBase 1 bits) (targetResidue a.1 + a.2.val * N)
          (writeBits (strideWires sourceBase 1 bits)
            (sourceResidue a.1.1 + a.1.2.val * N)
            (writeBits (strideWires EW 1 expBits) a.1.1.val bg))),
        funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) := by
  intro a b hab
  have heq := congrArg Fin.val hab
  have hbgT (e x i : Nat) (hi : i < bits) :
      writeBits (strideWires sourceBase 1 bits) x
        (writeBits (strideWires EW 1 expBits) e bg) (targetBase + i) =
        bg (targetBase + i) := by
    rw [writeBits_stride_off sourceBase 1 x bits _ (targetBase + i) (by
      intro k hk hh
      rcases hsep with hsep | hsep <;> omega),
      writeBits_stride_off EW 1 e expBits bg (targetBase + i) (by
        intro k hk hh
        omega)]
  have hbgS (e i : Nat) (hi : i < bits) :
      writeBits (strideWires EW 1 expBits) e bg (sourceBase + i) = bg (sourceBase + i) := by
    exact writeBits_stride_off EW 1 e expBits bg (sourceBase + i) (by
      intro k hk hh
      omega)
  have ht := (write_band_index_iff dim targetBase bits _ _ _ _ (by omega)
    (FormalRV.QParamSpec.BasisEncodingValidity.coset_term_lt bits cm N _ _ hcap
      (htarget a.1) a.2.isLt)
    (FormalRV.QParamSpec.BasisEncodingValidity.coset_term_lt bits cm N _ _ hcap
      (htarget b.1) b.2.isLt) (by
        intro i hi
        rw [hbgT _ _ _ hi, hbgT _ _ _ hi])).mp heq
  have hs := (write_band_index_iff dim sourceBase bits _ _ _ _ (by omega)
    (FormalRV.QParamSpec.BasisEncodingValidity.coset_term_lt bits cm N _ _ hcap
      (hsource a.1.1) a.1.2.isLt)
    (FormalRV.QParamSpec.BasisEncodingValidity.coset_term_lt bits cm N _ _ hcap
      (hsource b.1.1) b.1.2.isLt) (by
        intro i hi
        rw [hbgS _ _ hi, hbgS _ _ hi])).mp ht.2
  have he := (write_band_index_iff dim EW expBits _ _ bg bg hfit a.1.1.isLt b.1.1.isLt
    (by intros; rfl)).mp hs.2
  have hae : a.1.1 = b.1.1 := Fin.ext he.1
  have hai : a.1.2 = b.1.2 := Fin.ext
    ((coset_word_eq_iff N _ _ _ _ (hsource a.1.1) (hsource b.1.1)).mp hs.1).2
  have haj : a.2 = b.2 := Fin.ext
    ((coset_word_eq_iff N _ _ _ _ (htarget a.1) (htarget b.1)).mp ht.1).2
  exact Prod.ext (Prod.ext hae hai) haj

/-- The labelled support is exactly the image of its finite seed family. -/
theorem bandCosetSupport_eq_image {α : Type*} [Fintype α]
    (dim bits cm N rb : Nat) (bg : α → Nat → Bool) (offset : α → Nat) :
    bandCosetSupport dim bits cm N rb Finset.univ bg offset =
      Finset.univ.image (fun a : α × Fin (2 ^ cm) ↦
        (⟨funbool_to_nat dim (writeBits (strideWires rb 1 bits)
          (offset a.1 + a.2.val * N) (bg a.1)), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) := by
  ext z
  simp only [bandCosetSupport, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, j, hj, he⟩
    exact ⟨(a, ⟨j, hj⟩), he⟩
  · rintro ⟨⟨a, j⟩, he⟩
    exact ⟨a, j.val, j.isLt, he⟩

#verify_clean loaded_index_congr
#verify_clean loaded_index_injective
#verify_clean loadedPermutation
#verify_clean loadedPermutation_basis
#verify_clean loaded_write_target
#verify_clean loaded_coset_support_card_le_two
#verify_clean loaded_labelled_support_card_le
#verify_clean two_coset_family_injective
#verify_clean bandCosetSupport_eq_image

end FormalRV.Audit.GidneyEkera2021.HoareLoadedSupport
