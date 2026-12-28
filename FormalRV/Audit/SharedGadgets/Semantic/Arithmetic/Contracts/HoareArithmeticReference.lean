import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareModExpError
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.HoareCosetIQFT
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareExponentTableValue
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedModExp
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedNormalization
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoarePassResidue
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.QParamSpec.Basis.Readout.IQFTLadder

/-!
# The arithmetic reference is the ideal IQFT input

This module identifies the arithmetic reference exactly with the already proved ideal IQFT input:
`arithmetic_reference_eq_cosetKet` shows that the final arithmetic reference is the two-coset input
of the parsed IQFT/readout theorem, with the actual register parity and physical exponent-bit order,
and `logicalResidue_packed` that its natural residue is the value of the signed modular label the
Fourier input uses. The proof reindexes the actual packed exponent word and both coset seeds
(`packedInputEquiv`); it assumes no equality or distribution of output states.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.HoareArithmeticReference

open scoped BigOperators Classical
open FormalRV.Core
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.QParamSpec (revN)
open FormalRV.QParamSpec.QftInv (revN_lt revN_revN)
open FormalRV.Audit.SharedGadgets.HoareLoadedNormalization
  FormalRV.Audit.SharedGadgets.HoarePassResidue FormalRV.Audit.SharedGadgets.HoareModExpError
  FormalRV.Audit.SharedGadgets.HoareLoadedModExp
open FormalRV.Audit.SharedGadgets.HoareCosetIQFT
  FormalRV.Audit.SharedGadgets.HoareExponentTableValue FormalRV.Audit.SharedGadgets.SemanticProof

/-- The maintained within-register bit reversal is a bijection on bounded words. -/
def reverseWordEquiv (n : Nat) : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
  Function.Involutive.toPerm (fun a ↦ ⟨revN n a.val, revN_lt n a.val⟩)
    (fun a ↦ Fin.ext (revN_revN n a.val a.isLt))

/-- Logical EH input words index the actual physical packed exponent register. -/
def packedInputEquiv (na nb : Nat) :
    (Fin (2 ^ na) × Fin (2 ^ nb)) ≃ Fin (2 ^ (na + nb)) :=
  (Equiv.prodCongr (reverseWordEquiv na) (reverseWordEquiv nb)).trans
    (packedOutputEquiv na nb)

theorem packedInputEquiv_val (na nb : Nat) (ab : Fin (2 ^ na) × Fin (2 ^ nb)) :
    (packedInputEquiv na nb ab).val = revN na ab.1.val + 2 ^ na * revN nb ab.2.val := rfl

/-- The source's divisibility and total-size clauses determine its two exact
counts of exponent windows. -/
theorem source_window_counts (we na nb mults : Nat) (hwe : 0 < we)
    (hmod : na % we = 0) (hsize : mults * we = na + nb) :
    (na / we) * we = na ∧ (mults - na / we) * we = nb ∧
      na / we + (mults - na / we) = mults := by
  have hleft : (na / we) * we = na := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hle : na / we ≤ mults := by nlinarith
  refine ⟨hleft, ?_, by omega⟩
  rw [Nat.sub_mul, hsize, hleft]
  omega

/-- The arithmetic reference's natural residue is exactly the value of the
signed modular label used by the existing Fourier input. -/
theorem logicalResidue_packed (g gInv p q we na nb mults a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q))
    (hInv : (g * gInv) % (p * q) = 1 % (p * q))
    (hwe : 0 < we) (hmod : na % we = 0) (hsize : mults * we = na + nb)
    (ha : a < 2 ^ na) (hb : b < 2 ^ nb) :
    logicalResidue (p * q) g gInv we na mults mults (revN na a + 2 ^ na * revN nb b) =
      ((ZMod.unitOfCoprime g hg ^ ((a : ℤ) - ((p + q : Nat) : ℤ) * b) :
        (ZMod (p * q))ˣ) : ZMod (p * q)).val := by
  obtain ⟨hl, hr, hc⟩ := source_window_counts we na nb mults hwe hmod hsize
  have h := packed_register_product_signed g gInv p q we (na / we) (mults - na / we)
    a b hp hq hpq hg hInv hwe (by simpa only [hl] using ha) (by simpa only [hr] using hb)
  rw [hl, hr, hc] at h
  have hv := congrArg (fun z : ZMod (p * q) ↦ z.val) h
  simpa only [ZMod.val_natCast, Nat.mod_mod, logicalResidue] using hv

/-- Move the already defined whole exponent-band write past both data writes,
then split it into the two reversed exponent registers used by IQFT. -/
theorem split_exponent_after_cosets (bits pb wb EW na nb x y a b : Nat)
    (bg : Nat → Bool) (hp : pb + bits ≤ EW) (hw : wb + bits ≤ EW) (ha : a < 2 ^ na) :
    writeBits (strideWires wb 1 bits) y
      (writeBits (strideWires pb 1 bits) x
        (writeBits (strideWires EW 1 (na + nb)) (a + 2 ^ na * b) bg)) =
      writeBits (strideWires (EW + na) 1 nb) b
        (writeBits (strideWires EW 1 na) a
          (writeBits (strideWires wb 1 bits) y (writeBits (strideWires pb 1 bits) x bg))) := by
  rw [write_bands_commute EW (na + nb) pb bits (a + 2 ^ na * b) x (Or.inr hp) bg,
    write_bands_commute EW (na + nb) wb bits (a + 2 ^ na * b) y (Or.inr hw) _,
    iqr_writeBits_splice EW na nb a b _ ha, iqr_writeBits_eq_bandOverW]

/-- Fixing the physical order of the two coset registers only reindexes their
seeds when the final active arithmetic register is the higher one. -/
theorem ideal_family_ordered_ket (dim bits cm N g gInv we nA mults pb wb EW expBits : Nat)
    (bg : Nat → Bool) (hsep : pb + bits ≤ wb) (c : ℂ) :
    (∑ a, c • f_to_vec dim
      (idealFamily bits cm N g gInv we nA mults pb wb EW expBits mults bg a)) =
    ∑ a, c • f_to_vec dim
      (twoCosetBasis bits cm N pb wb EW expBits bg
        (fun e ↦ if decide (mults % 2 = 1) then 0
          else logicalResidue N g gInv we nA mults mults e.val)
        (fun a ↦ if decide (mults % 2 = 1)
          then logicalResidue N g gInv we nA mults mults a.1.val else 0) a) := by
  have horder : pb ≤ wb := by omega
  by_cases hm : mults % 2 = 0
  · have hnext : (mults + 1) % 2 = 1 := by omega
    simp only [idealFamily, activeBase, hm, hnext, Nat.zero_mul, Nat.one_mul,
      Nat.add_zero, Nat.add_sub_of_le horder, show ¬ (0 : Nat) = 1 from by decide,
      decide_false, Bool.false_eq_true, ↓reduceIte]
  · have hm' : mults % 2 = 1 := by omega
    have hnext : (mults + 1) % 2 = 0 := by omega
    simpa only [idealFamily, activeBase, hm', hnext, Nat.zero_mul, Nat.one_mul,
      Nat.add_zero, Nat.add_sub_of_le horder, decide_true, ↓reduceIte] using
      two_coset_roles_ket dim bits cm N wb pb EW expBits bg
        (fun e ↦ logicalResidue N g gInv we nA mults mults e.val) (fun _ ↦ 0) (Or.inr hsep) c

private theorem uniform_coset_sum_order (dim cm na nb : Nat) (C H : ℂ)
    (F : Nat → Nat → Fin (2 ^ cm) → Fin (2 ^ cm) → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ a : Fin (2 ^ na), ∑ b : Fin (2 ^ nb), ∑ i : Fin (2 ^ cm), ∑ j : Fin (2 ^ cm),
      (C * H) • F a.val b.val i j) =
    ∑ ij : Fin (2 ^ cm) × Fin (2 ^ cm), C •
      (∑ a ∈ Finset.range (2 ^ na), ∑ b ∈ Finset.range (2 ^ nb), H • F a b ij.1 ij.2) := by
  calc
    _ = ∑ ij : Fin (2 ^ cm) × Fin (2 ^ cm),
        ∑ a : Fin (2 ^ na), ∑ b : Fin (2 ^ nb), (C * H) • F a.val b.val ij.1 ij.2 := by
      simpa only [Fintype.sum_prod_type] using
        Fintype.sum_equiv (Equiv.prodComm (Fin (2 ^ na) × Fin (2 ^ nb))
          (Fin (2 ^ cm) × Fin (2 ^ cm)))
          (fun abij ↦ (C * H) • F abij.1.1.val abij.1.2.val abij.2.1 abij.2.2)
          (fun ijab ↦ (C * H) • F ijab.2.1.val ijab.2.2.val ijab.1.1 ijab.1.2)
          (fun _ ↦ rfl)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ij _
      simp only [Finset.smul_sum, smul_smul]
      rw [Fin.sum_univ_eq_sum_range (fun a ↦
        ∑ b : Fin (2 ^ nb), (C * H) • F a b.val ij.1 ij.2) (2 ^ na)]
      apply Finset.sum_congr rfl
      intro a _
      exact Fin.sum_univ_eq_sum_range (fun b ↦ (C * H) • F a b ij.1 ij.2) (2 ^ nb)

/-- The final arithmetic reference is exactly the two-coset input of the already
proved parsed IQFT/readout theorem, with the actual register parity and physical
exponent-bit order. No equality of quantum states is assumed. -/
theorem arithmetic_reference_eq_cosetKet
    (dim bits cm g gInv p q we mults pb wb EW ℓ m : Nat)
    (bg : Nat → Bool)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q))
    (hInv : (g * gInv) % (p * q) = 1 % (p * q))
    (hwe : 0 < we) (hmod : (ℓ + m) % we = 0)
    (hsize : mults * we = (ℓ + m) + ℓ)
    (hsep : pb + bits ≤ wb) (hbefore : wb + bits ≤ EW) :
    (∑ a, ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)) •
      f_to_vec dim (idealFamily bits cm (p * q) g gInv we (ℓ + m) mults pb wb EW
        ((ℓ + m) + ℓ) mults bg a)) =
      idealCosetKet (decide (mults % 2 = 1)) dim bits cm (p * q) pb wb EW g ℓ m
        (p + q) bg hg := by
  let c := (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)
  let residue := fun a b : Nat ↦
    ((ZMod.unitOfCoprime g hg ^ ((a : ℤ) - ((p + q : Nat) : ℤ) * b) :
      (ZMod (p * q))ˣ) : ZMod (p * q)).val
  let basis := fun (a b : Nat) (i j : Fin (2 ^ cm)) ↦
    writeBits (strideWires (EW + (ℓ + m)) 1 ℓ) (revN ℓ b)
      (writeBits (strideWires EW 1 (ℓ + m)) (revN (ℓ + m) a)
        (writeBits (strideWires wb 1 bits)
          ((if decide (mults % 2 = 1) then residue a b else 0) + j.val * (p * q))
          (writeBits (strideWires pb 1 bits)
            ((if decide (mults % 2 = 1) then 0 else residue a b) + i.val * (p * q)) bg)))
  let ordered := fun (e : Fin (2 ^ ((ℓ + m) + ℓ))) (i j : Fin (2 ^ cm)) ↦
    c • f_to_vec dim
      (writeBits (strideWires wb 1 bits)
        ((if decide (mults % 2 = 1) then
          logicalResidue (p * q) g gInv we (ℓ + m) mults mults e.val else 0) + j.val * (p * q))
        (writeBits (strideWires pb 1 bits)
          ((if decide (mults % 2 = 1) then 0 else
            logicalResidue (p * q) g gInv we (ℓ + m) mults mults e.val) + i.val * (p * q))
          (writeBits (strideWires EW 1 ((ℓ + m) + ℓ)) e.val bg)))
  rw [ideal_family_ordered_ket dim bits cm (p * q) g gInv we (ℓ + m) mults pb wb EW
    ((ℓ + m) + ℓ) bg hsep c]
  simp only [Fintype.sum_prod_type, twoCosetBasis]
  change (∑ e, ∑ i, ∑ j, ordered e i j) = _
  calc
    _ = ∑ ab : Fin (2 ^ (ℓ + m)) × Fin (2 ^ ℓ), ∑ i, ∑ j,
        ordered (packedInputEquiv (ℓ + m) ℓ ab) i j :=
      (Fintype.sum_equiv (packedInputEquiv (ℓ + m) ℓ) _ _ (fun _ ↦ rfl)).symm
    _ = ∑ a : Fin (2 ^ (ℓ + m)), ∑ b : Fin (2 ^ ℓ), ∑ i : Fin (2 ^ cm), ∑ j : Fin (2 ^ cm),
        c • f_to_vec dim (basis a.val b.val i j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [ordered, basis]
      rw [packedInputEquiv_val]
      have hres := logicalResidue_packed g gInv p q we (ℓ + m) ℓ mults a.val b.val
        hp hq hpq hg hInv hwe hmod hsize a.isLt b.isLt
      simp only [hres]
      apply congrArg (fun f : Nat → Bool ↦ c • f_to_vec dim f)
      exact split_exponent_after_cosets bits pb wb EW (ℓ + m) ℓ
        ((if decide (mults % 2 = 1) then 0 else residue a.val b.val) + i.val * (p * q))
        ((if decide (mults % 2 = 1) then residue a.val b.val else 0) + j.val * (p * q))
        (revN (ℓ + m) a.val) (revN ℓ b.val) bg (by omega) hbefore (revN_lt _ _)
    _ = _ := by
      have hdegree : (ℓ + m) + ℓ = 2 * ℓ + m := by omega
      simpa only [c, hdegree, basis, residue, idealCosetKet] using
        uniform_coset_sum_order dim cm (ℓ + m) ℓ (1 / (2 ^ cm : Nat) : ℂ)
          ((Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m))
          (fun a b i j ↦ f_to_vec dim (basis a b i j))

#verify_clean reverseWordEquiv
#verify_clean packedInputEquiv
#verify_clean packedInputEquiv_val
#verify_clean source_window_counts
#verify_clean logicalResidue_packed
#verify_clean split_exponent_after_cosets
#verify_clean ideal_family_ordered_ket
#verify_clean arithmetic_reference_eq_cosetKet

end FormalRV.Audit.SharedGadgets.HoareArithmeticReference
