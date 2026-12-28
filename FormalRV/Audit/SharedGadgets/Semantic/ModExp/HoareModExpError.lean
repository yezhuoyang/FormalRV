import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareModExpSupport
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap
import FormalRV.QParamSpec.Basis.Probability.PureEventDistance
import FormalRV.Shor.EkeraHastad.ArithmeticBudget
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPass
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedNormalization

/-!
# Support and vector error of the source modular-exponentiation loop

This module bounds the error of the complete source modular-exponentiation loop, with both coset
registers and physical exponent words explicit. The reference residue `logicalResidue` is the
product of the source's selected modular factors, and each local comparison is discharged by the
two-pass table arithmetic (`multiplication_ideal_discrepancy`). The loop accumulates only a linear
number of discrepancies (`modexp_support_discrepancy`), and the normalized loop vector and its
reference `idealFamily` are close (`modexp_vector_error`); `actualFamily` is the loop's output
family.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareModExpError

open scoped BigOperators symmDiff Classical
open FormalRV.Core FormalRV.Arithmetic
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisEncodingValidity
open FormalRV.QParamSpec.BasisPermutationOverlap
open FormalRV.QParamSpec.BasisUniformSupport
open FormalRV.Shor.WindowedArith
open HoareLoadedArithmetic (loadedAddAction)
open FormalRV.Audit.SharedGadgets.HoareLoadedSupport
  FormalRV.Audit.SharedGadgets.HoareLoadedNormalization
  FormalRV.Audit.SharedGadgets.HoareLoadedPassError FormalRV.Audit.SharedGadgets.HoarePassResidue
open FormalRV.Audit.SharedGadgets.HoareModularTableValue
  FormalRV.Audit.SharedGadgets.HoareModExpSupport FormalRV.Audit.SharedGadgets.HoareLoadedModExp
  FormalRV.Audit.SharedGadgets.HoareWindowValue

/-- Declared zero padding supplies the part of the source word beyond the actual
coset register; the underlying writes are the maintained basis operations. -/
theorem source_background_bits (bits span base EW expBits word exp : Nat)
    (bg : Nat → Bool) (hword : word < 2 ^ bits) (hgap : base + span ≤ EW)
    (hpad : ∀ i, bits ≤ i → i < span → bg (base + i) = false) :
    ∀ i < span,
      writeBits (strideWires base 1 bits) word
        (writeBits (strideWires EW 1 expBits) exp bg) (base + i) = word.testBit i := by
  intro i hi
  by_cases hib : i < bits
  · simpa only [Nat.one_mul] using writeBits_stride_at base 1 word (by omega) bits
      (writeBits (strideWires EW 1 expBits) exp bg) i hib
  · rw [writeBits_stride_off base 1 word bits _ (base + i) (by intros; omega),
      writeBits_stride_off EW 1 exp expBits bg (base + i) (by intros; omega),
      hpad i (by omega) hi,
      Nat.testBit_eq_false_of_lt (hword.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : bits ≤ i)))]

/-- The exponent window read by the actual source action is the corresponding
window of the packed physical word. Reversal is handled by the existing factor
product theorem, not by changing this physical decoder. -/
theorem exponent_background_bits (bits base EW expBits word exp we m : Nat)
    (bg : Nat → Bool) (hgap : base + bits ≤ EW) (hfit : (m + 1) * we ≤ expBits) :
    ∀ i < we,
      writeBits (strideWires base 1 bits) word
        (writeBits (strideWires EW 1 expBits) exp bg) (EW + m * we + i) =
      (window we exp m).testBit i := by
  intro i hi
  rw [writeBits_stride_off base 1 word bits _ (EW + m * we + i) (by intros; omega),
    Arithmetic.Windowed.window_testBit we exp m i hi]
  have hm : m * we + i < expBits := by nlinarith
  simpa only [Nat.one_mul, Nat.add_assoc] using
    writeBits_stride_at EW 1 exp (by omega) expBits bg (m * we + i) hm

/-- The reference logical residue is the product of the factors selected by the
actual packed exponent word. It is independent of both physical coset seeds. -/
def logicalResidue (N g gInv we nA mults m e : Nat) : Nat :=
  (∏ j ∈ Finset.range m, factorN N g gInv we nA mults j (window we e j)) % N

theorem logicalResidue_succ (N g gInv we nA mults m e : Nat) :
    logicalResidue N g gInv we nA mults (m + 1) e =
      factorN N g gInv we nA mults m (window we e m) *
        logicalResidue N g gInv we nA mults m e % N := by
  simp only [logicalResidue, Finset.prod_range_succ, Nat.mul_mod_mod]
  rw [Nat.mul_comm]

theorem activeBase_period (pb wb m : Nat) :
    activeBase pb wb (m + 1 + 1) = activeBase pb wb m := by
  unfold activeBase
  rw [show (m + 1 + 1) % 2 = m % 2 from by omega]

/-- Every source-window address is outside the other arithmetic register when
the full declared source span and accumulator bits occupy disjoint regions. -/
theorem source_windows_disjoint (s t bits windows wm : Nat)
    (hst : s + max bits (windows * wm) ≤ t ∨ t + max bits (windows * wm) ≤ s) :
    ∀ j < windows, ∀ i < wm, ¬ (t ≤ s + j * wm + i ∧ s + j * wm + i < t + bits) := by
  intro j hj i hi
  have hmul := Nat.mul_le_mul_right wm (Nat.succ_le_of_lt hj)
  have hbits : bits ≤ max bits (windows * wm) := le_max_left _ _
  have hspan : windows * wm ≤ max bits (windows * wm) := le_max_right _ _
  simp only [Nat.succ_mul] at hmul
  rcases hst with hst | hst <;> omega

/-- The exact source multiplication action is a physical-basis permutation,
including both actual pass folds and their alternating source/target roles. -/
theorem multiplication_permutation_exists
    (dim bits we wm windows tSize pb wb EW expBits m : Nat) (T : Nat → Nat)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfit : EW + expBits ≤ dim) (hexp : (m + 1) * we ≤ expBits) :
    ∃ p : Equiv.Perm (Fin (2 ^ dim)), ∀ f : Nat → Bool,
      p ⟨funbool_to_nat dim f, funbool_to_nat_lt dim _⟩ =
        ⟨funbool_to_nat dim (multiplicationAction we wm bits pb wb EW m windows tSize T f),
          funbool_to_nat_lt dim _⟩ := by
  let src := activeBase pb wb m
  let tgt := activeBase pb wb (m + 1)
  have hmaxBits : bits ≤ max bits (windows * wm) := le_max_left _ _
  have hmaxSpan : windows * wm ≤ max bits (windows * wm) := le_max_right _ _
  have hbases := activeBase_cases pb wb m (by omega)
  have hsep : src + max bits (windows * wm) ≤ tgt ∨
      tgt + max bits (windows * wm) ≤ src := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [src, tgt, hs, ht] <;> omega
  have hsrc : src + max bits (windows * wm) ≤ EW := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [src, hs] <;> omega
  have htgt : tgt + max bits (windows * wm) ≤ EW := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [tgt, ht] <;> omega
  have hE : EW + m * we + we ≤ dim := by nlinarith
  have hS : src + windows * wm ≤ dim := by omega
  have hT : tgt + windows * wm ≤ dim := by omega
  have hsb : src + bits ≤ dim := by omega
  have htb : tgt + bits ≤ dim := by omega
  have heS : ∀ i < we, ¬ (src ≤ EW + m * we + i ∧ EW + m * we + i < src + bits) := by
    intros; omega
  have heT : ∀ i < we, ¬ (tgt ≤ EW + m * we + i ∧ EW + m * we + i < tgt + bits) := by
    intros; omega
  let p0 := passPermutation dim we wm bits (EW + m * we) src tgt windows
    (fun k ↦ ((2 * m + 0) * windows + k) * tSize) T hE hS htb heT
    (source_windows_disjoint src tgt bits windows wm hsep)
  let p1 := passPermutation dim we wm bits (EW + m * we) tgt src windows
    (fun k ↦ ((2 * m + 1) * windows + k) * tSize) T hE hT hsb heS
    (source_windows_disjoint tgt src bits windows wm hsep.symm)
  refine ⟨p0.trans p1, ?_⟩
  intro f
  simp only [Equiv.trans_apply, p0, p1, passPermutation_basis,
    multiplicationAction, src, tgt]

/-- Concrete two-coset reference after a prefix of source multiplications. -/
def idealFamily (bits cm N g gInv we nA mults pb wb EW expBits m : Nat)
    (bg : Nat → Bool) : ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) → Nat → Bool :=
  twoCosetBasis bits cm N (activeBase pb wb m) (activeBase pb wb (m + 1)) EW expBits bg
    (fun e ↦ logicalResidue N g gInv we nA mults m e.val) (fun _ ↦ 0)

/-- The existing physical basis indices of the concrete reference family. -/
def idealSupport (dim bits cm N g gInv we nA mults pb wb EW expBits m : Nat)
    (bg : Nat → Bool) : Finset (Fin (2 ^ dim)) :=
  Finset.univ.image fun a ↦
    ⟨funbool_to_nat dim (idealFamily bits cm N g gInv we nA mults pb wb EW expBits m bg a),
      funbool_to_nat_lt dim _⟩

/-- At the initial prefix the reference is exactly preparation's logical one
and logical zero cosets, in the source's original physical register order. -/
theorem initial_family (bits cm N g gInv we nA mults pb wb EW expBits : Nat)
    (bg : Nat → Bool) (hN : 1 < N) (horder : pb ≤ wb) :
    idealFamily bits cm N g gInv we nA mults pb wb EW expBits 0 bg =
      twoCosetBasis bits cm N pb wb EW expBits bg (fun _ ↦ 1) (fun _ ↦ 0) := by
  simp only [idealFamily, logicalResidue, Finset.prod_range_zero, Nat.mod_eq_of_lt hN,
    activeBase, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    show 1 % 2 = 1 from by decide, Nat.one_mul, Nat.add_sub_of_le horder]

/-- Each literal source multiplication reaches the next modular-product reference
up to the already proved two-pass boundary count. Physical bit pins are derived
from the two writes and declared zero padding, rather than supplied by the caller. -/
theorem multiplication_ideal_discrepancy
    (dim bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m : Nat)
    (T : Nat → Nat) (bg : Nat → Bool)
    (hbits : 0 < bits) (hN : 0 < N) (hInv : (g * gInv) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfit : EW + expBits ≤ dim) (hexp : (m + 1) * we ≤ expBits)
    (hpadP : ∀ i, bits ≤ i → i < windows * wm → bg (pb + i) = false)
    (hpadW : ∀ i, bits ≤ i → i < windows * wm → bg (wb + i) = false)
    (htable : ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA mults m pass k a) :
    ((Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
      (multiplicationAction we wm bits pb wb EW m windows tSize T
        (idealFamily bits cm N g gInv we nA mults pb wb EW expBits m bg a)),
          funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
      idealSupport dim bits cm N g gInv we nA mults pb wb EW expBits (m + 1) bg).card ≤
      4 * windows * (2 ^ expBits * 2 ^ cm) := by
  let src := activeBase pb wb m
  let tgt := activeBase pb wb (m + 1)
  have hmaxBits : bits ≤ max bits (windows * wm) := le_max_left _ _
  have hmaxSpan : windows * wm ≤ max bits (windows * wm) := le_max_right _ _
  have hbases := activeBase_cases pb wb m (by omega)
  have hsep : src + max bits (windows * wm) ≤ tgt ∨
      tgt + max bits (windows * wm) ≤ src := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [src, tgt, hs, ht] <;> omega
  have hsrc : src + max bits (windows * wm) ≤ EW := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [src, hs] <;> omega
  have htgt : tgt + max bits (windows * wm) ≤ EW := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [tgt, ht] <;> omega
  have hpadSrc : ∀ i, bits ≤ i → i < windows * wm → bg (src + i) = false := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [src, hs] using hpadP
    · simpa only [src, hs] using hpadW
  have hpadTgt : ∀ i, bits ≤ i → i < windows * wm → bg (tgt + i) = false := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [tgt, ht] using hpadW
    · simpa only [tgt, ht] using hpadP
  let r := fun e : Fin (2 ^ expBits) ↦ logicalResidue N g gInv we nA mults m e.val
  let eword := fun e : Fin (2 ^ expBits) ↦ window we e.val m
  let product := fun e ↦ factorN N g gInv we nA mults m (eword e) * r e % N
  have hr : ∀ e, r e < N := fun _ ↦ Nat.mod_lt _ hN
  have hpr : ∀ e, product e < N := fun _ ↦ Nat.mod_lt _ hN
  have h := two_pass_support_discrepancy dim bits cm N g gInv we wm nA mults m windows
    tSize (EW + m * we) src tgt EW expBits T bg eword r
    (by rcases hsep with hsep | hsep <;> omega) hbits hN hInv
    (fun e ↦ window_lt we e.val m) hr hcap hcover hts
    (by nlinarith) (by omega) (by omega) (by omega) (by omega)
    (by intros; omega) (by intros; omega)
    (source_windows_disjoint src tgt bits windows wm hsep)
    (source_windows_disjoint tgt src bits windows wm hsep.symm)
    htable
    (fun a ↦ exponent_background_bits bits src EW expBits _ a.1.val we m bg (by omega) hexp)
    (fun a ↦ exponent_background_bits bits tgt EW expBits _ a.1.val we m bg (by omega) hexp)
    (fun a ↦ source_background_bits bits (windows * wm) src EW expBits _ a.1.val bg
      (coset_term_lt bits cm N (r a.1) a.2.val hcap (hr a.1) a.2.isLt) (by omega) hpadSrc)
    (fun a ↦ source_background_bits bits (windows * wm) tgt EW expBits _ a.1.val bg
      (coset_term_lt bits cm N (product a.1) a.2.val hcap (hpr a.1) a.2.isLt)
      (by omega) hpadTgt)
  simpa only [idealSupport, idealFamily, multiplicationAction, src, tgt, r, eword,
    activeBase_period, logicalResidue_succ] using h

/-- The existing outer source fold on the concrete initial two-coset family. -/
def actualFamily (bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m : Nat)
    (T : Nat → Nat) (bg : Nat → Bool)
    (a : (Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) : Nat → Bool :=
  (List.range m).foldl
    (fun f j ↦ multiplicationAction we wm bits pb wb EW j windows tSize T f)
    (idealFamily bits cm N g gInv we nA mults pb wb EW expBits 0 bg a)

/-- The complete source loop accumulates only a linear number of discrepancies.
Every local comparison is proved from the actual modular table equations and
physical register layout; no local or global support-comparison premise remains. -/
theorem modexp_support_discrepancy
    (dim bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits : Nat)
    (T : Nat → Nat) (bg : Nat → Bool)
    (hbits : 0 < bits) (hN : 0 < N) (hInv : (g * gInv) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfit : EW + expBits ≤ dim) (hexp : mults * we ≤ expBits)
    (hpadP : ∀ i, bits ≤ i → i < windows * wm → bg (pb + i) = false)
    (hpadW : ∀ i, bits ≤ i → i < windows * wm → bg (wb + i) = false)
    (htable : ∀ m < mults, ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA mults m pass k a) :
    ∀ m ≤ mults,
      ((Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
        (actualFamily bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m T bg a),
          funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
        idealSupport dim bits cm N g gInv we nA mults pb wb EW expBits m bg).card ≤
        4 * m * windows * (2 ^ expBits * 2 ^ cm) := by
  let physical := fun m ↦ Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
    (actualFamily bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m T bg a),
      funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))
  let ideal := fun m ↦ idealSupport dim bits cm N g gInv we nA mults pb wb EW expBits m bg
  change ∀ m ≤ mults, (physical m ∆ ideal m).card ≤ _
  intro m
  induction m with
  | zero => intro _; simp [physical, ideal, actualFamily, idealSupport]
  | succ m ih =>
    intro hm
    have hm' : m < mults := by omega
    have hex : (m + 1) * we ≤ expBits :=
      (Nat.mul_le_mul_right we (by omega : m + 1 ≤ mults)).trans hexp
    obtain ⟨p, hpact⟩ := multiplication_permutation_exists dim bits we wm windows tSize
      pb wb EW expBits m T hp hw hfit hex
    have hphysical : physical (m + 1) = (physical m).image p := by
      simp only [physical, Finset.image_image, Function.comp_def, hpact,
        actualFamily, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep : ((ideal m).image p ∆ ideal (m + 1)).card ≤
        4 * windows * (2 ^ expBits * 2 ^ cm) := by
      have h := multiplication_ideal_discrepancy dim bits cm N g gInv we wm nA mults
        windows tSize pb wb EW expBits m T bg hbits hN hInv hcap hcover hts hp hw hfit
        hex hpadP hpadW (htable m hm')
      simpa only [ideal, idealSupport, Finset.image_image, Function.comp_def, hpact] using h
    calc
      (physical (m + 1) ∆ ideal (m + 1)).card ≤
          (physical (m + 1) ∆ (ideal m).image p).card +
            ((ideal m).image p ∆ ideal (m + 1)).card := card_symmDiff_triangle _ _ _
      _ = (physical m ∆ ideal m).card + ((ideal m).image p ∆ ideal (m + 1)).card := by
        rw [hphysical, card_symmDiff_image_perm]
      _ ≤ 4 * m * windows * (2 ^ expBits * 2 ^ cm) +
          4 * windows * (2 ^ expBits * 2 ^ cm) := Nat.add_le_add (ih (by omega)) hstep
      _ = 4 * (m + 1) * windows * (2 ^ expBits * 2 ^ cm) := by ring

/-- The actual outer fold preserves distinct physical input indices. This is the
permutation fact needed to normalize its explicit finite superposition. -/
theorem modexp_fold_index_injective
    (dim bits we wm mults windows tSize pb wb EW expBits : Nat) (T : Nat → Nat)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfit : EW + expBits ≤ dim) (hexp : mults * we ≤ expBits) :
    ∀ m ≤ mults, ∀ f g : Nat → Bool,
      funbool_to_nat dim ((List.range m).foldl
        (fun h j ↦ multiplicationAction we wm bits pb wb EW j windows tSize T h) f) =
      funbool_to_nat dim ((List.range m).foldl
        (fun h j ↦ multiplicationAction we wm bits pb wb EW j windows tSize T h) g) →
      funbool_to_nat dim f = funbool_to_nat dim g := by
  intro m
  induction m with
  | zero => intro _ _ _ h; exact h
  | succ m ih =>
    intro hm f g hfg
    obtain ⟨p, hpact⟩ := multiplication_permutation_exists dim bits we wm windows tSize
      pb wb EW expBits m T hp hw hfit
      ((Nat.mul_le_mul_right we (by omega : m + 1 ≤ mults)).trans hexp)
    apply ih (by omega) f g
    have h :
        (⟨funbool_to_nat dim ((List.range m).foldl
          (fun h j ↦ multiplicationAction we wm bits pb wb EW j windows tSize T h) f),
            funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim)) =
        ⟨funbool_to_nat dim ((List.range m).foldl
          (fun h j ↦ multiplicationAction we wm bits pb wb EW j windows tSize T h) g),
            funbool_to_nat_lt dim _⟩ := by
      apply p.injective
      rw [hpact, hpact]
      apply Fin.ext
      simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] using hfg
    exact congrArg Fin.val h

/-- Each endpoint reference has distinct physical indices, with the complete
exponent word and both finite coset seeds still present. -/
theorem ideal_index_injective
    (dim bits cm N g gInv we nA mults pb wb EW expBits m : Nat) (bg : Nat → Bool)
    (hN : 0 < N) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hp : pb + bits ≤ wb) (hw : wb + bits ≤ EW) (hfit : EW + expBits ≤ dim) :
    Function.Injective (fun a ↦ funbool_to_nat dim
      (idealFamily bits cm N g gInv we nA mults pb wb EW expBits m bg a)) := by
  have hb := activeBase_cases pb wb m (by omega)
  apply two_coset_index_injective dim bits cm N (activeBase pb wb m)
    (activeBase pb wb (m + 1)) EW expBits bg
    (fun e ↦ logicalResidue N g gInv we nA mults m e.val) (fun _ ↦ 0)
  · rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;> omega
  · rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs] <;> omega
  · rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [ht] <;> omega
  · exact hfit
  · exact hcap
  · intro e; exact Nat.mod_lt _ hN
  · intro _; exact hN

/-- The actual source-loop vector and modular-product reference are normalized,
and their squared distance is at most `2*K/2^cm` for `K = 2*m*windows` additions.
All support comparisons, coefficients, and normalization facts are proved here. -/
theorem modexp_vector_error
    (dim bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits : Nat)
    (T : Nat → Nat) (bg : Nat → Bool)
    (hbits : 0 < bits) (hN : 0 < N) (hInv : (g * gInv) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfit : EW + expBits ≤ dim) (hexp : mults * we ≤ expBits)
    (hpadP : ∀ i, bits ≤ i → i < windows * wm → bg (pb + i) = false)
    (hpadW : ∀ i, bits ≤ i → i < windows * wm → bg (wb + i) = false)
    (htable : ∀ m < mults, ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA mults m pass k a)
    (m : Nat) (hm : m ≤ mults) :
    let c := (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ expBits
    let actual := ∑ a, c • f_to_vec dim
      (actualFamily bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m T bg a)
    let ideal := ∑ a, c • f_to_vec dim
      (idealFamily bits cm N g gInv we nA mults pb wb EW expBits m bg a)
    (∑ i, Complex.normSq (actual i 0)) = 1 ∧
      (∑ i, Complex.normSq (ideal i 0)) = 1 ∧
      (∑ i, Complex.normSq (actual i 0 - ideal i 0)) ≤
        2 * (((2 * m * windows : Nat) : ℝ) / (2 : ℝ) ^ cm) := by
  intro c actual ideal
  have hmax : bits ≤ max bits (windows * wm) := le_max_left _ _
  have hinit := ideal_index_injective dim bits cm N g gInv we nA mults pb wb EW expBits
    0 bg hN hcap (by omega) (by omega) hfit
  have hideal := ideal_index_injective dim bits cm N g gInv we nA mults pb wb EW expBits
    m bg hN hcap (by omega) (by omega) hfit
  have hactual : Function.Injective (fun a ↦ funbool_to_nat dim
      (actualFamily bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m T bg a)) := by
    intro a b hab
    apply hinit
    exact modexp_fold_index_injective dim bits we wm mults windows tSize pb wb EW expBits
      T hp hw hfit hexp m hm _ _ hab
  have hcard : 0 < (Finset.univ : Finset
      ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm))).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hc : Complex.normSq c = 1 / ((Finset.univ : Finset
      ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm))).card : ℝ) := by
    simpa only [c, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
      two_coset_amplitude_weight cm expBits
  refine ⟨family_normalized dim Finset.univ _ c hcard hactual.injOn hc,
    family_normalized dim Finset.univ _ c hcard hideal.injOn hc, ?_⟩
  let S := Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
    (actualFamily bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m T bg a),
      funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))
  let I := idealSupport dim bits cm N g gInv we nA mults pb wb EW expBits m bg
  have ha : ∀ i, actual i 0 = if i ∈ S then c else 0 :=
    family_coeff dim Finset.univ _ c hactual.injOn
  have hi : ∀ i, ideal i 0 = if i ∈ I then c else 0 :=
    family_coeff dim Finset.univ _ c hideal.injOn
  rw [sum_normSq_sub_eq_card_symmDiff S I actual ideal c ha hi]
  have hd := modexp_support_discrepancy dim bits cm N g gInv we wm nA mults windows
    tSize pb wb EW expBits T bg hbits hN hInv hcap hcover hts hp hw hfit hexp hpadP hpadW
    htable m hm
  have hdr : ((S ∆ I).card : ℝ) ≤
      4 * (m : ℝ) * windows * ((2 ^ expBits * 2 ^ cm : Nat) : ℝ) := by exact_mod_cast hd
  calc
    ((S ∆ I).card : ℝ) * Complex.normSq c ≤
        (4 * (m : ℝ) * windows * ((2 ^ expBits * 2 ^ cm : Nat) : ℝ)) * Complex.normSq c :=
      mul_le_mul_of_nonneg_right hdr (Complex.normSq_nonneg c)
    _ = 2 * (((2 * m * windows : Nat) : ℝ) / (2 : ℝ) ^ cm) := by
      rw [show Complex.normSq c = _ from two_coset_amplitude_weight cm expBits]
      push_cast
      field_simp
      ring

#verify_clean source_background_bits
#verify_clean exponent_background_bits
#verify_clean logicalResidue_succ
#verify_clean activeBase_period
#verify_clean source_windows_disjoint
#verify_clean multiplication_permutation_exists
#verify_clean initial_family
#verify_clean multiplication_ideal_discrepancy
#verify_clean modexp_support_discrepancy
#verify_clean modexp_fold_index_injective
#verify_clean ideal_index_injective
#verify_clean modexp_vector_error

end FormalRV.Audit.SharedGadgets.HoareModExpError
