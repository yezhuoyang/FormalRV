import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.RwVector
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTPureBound
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Bridge

/-!
# The runway reference state at the vector level

This module proves that the ideal runway family, indexed by the two coset indices and the packed
exponent word, is the reference `rwIdealKet` (`rw_ideal_eq`). The running residue is the signed
modular label of the reversed exponent registers (`rres_packed`, from the straddled window product:
a window may cross from the first register into the second, and the last may run past the second's
end). The second base is Ekerå's `g^{f(N)}`, `f(N) = (N − 1)/2 − 2^m` (ePrint 2017/1122, App. A.2),
so the label's logarithm is the short `d = (p − 1)/2 + (q − 1)/2 − 2^m`; `normSq_amp` computes the
amplitude's weight.
-/

set_option autoImplicit false

/-! ## The runway reference state, at the vector level

The ideal runway family, indexed by the two coset indices and the packed exponent word, is the
reference `rwIdealKet`: the running residue is the signed modular label of the reversed exponent
registers (`rres_packed`, from the straddled window product: a window may cross from the first
register into the second, and the last may run past the second's end). The actual
family after the runway modular exponentiation is within `2·δ` of it (`rw_vector_error`). The
second base is Ekerå's `g^{f(N)}`, `f(N) = (N − 1)/2 − 2^m` (ePrint 2017/1122, App. A.2), so the
label's logarithm is the short `d = (p − 1)/2 + (q − 1)/2 − 2^m`. The success bound on this state
is `rw_pure_selected_ge_recoverable` (`TopRwRecover`). -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open scoped BigOperators
open Matrix
open FormalRV.Core
open FormalRV.QParamSpec (writeBits)
open FormalRV.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.SharedGadgets.HoareArithmeticReference (packedInputEquiv packedInputEquiv_val)
open FormalRV.Audit.SharedGadgets.HoareStraddledExponent (straddled_register_product_signed)
open FormalRV.QParamSpec (revN)
open FormalRV.QParamSpec.QftInv (revN_lt revN_revN)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)

theorem eWin_window (wE e j : Nat) : eWin wE e j = FormalRV.Shor.WindowedArith.window wE e j := by
  unfold eWin FormalRV.Shor.WindowedArith.window
  rw [Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.mul_comm]

/-- the running residue of a packed exponent word is its EH signed label -/
theorem rres_packed (g gInv p q wE nM ℓ m a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hInv : g * gInv % (p * q) = 1 % (p * q))
    (hs : 2 ^ m ≤ (p - 1) / 2 + (q - 1) / 2) (hcover : (ℓ + m) + ℓ ≤ nM * wE)
    (ha : a < 2 ^ (ℓ + m)) (hb : b < 2 ^ ℓ) :
    rresN (p * q) g gInv wE (ℓ + m) ((ℓ + m) + ℓ) nM
        (revN (ℓ + m) a + 2 ^ (ℓ + m) * revN ℓ b) =
      ((ZMod.unitOfCoprime g hg ^
        ((a : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - 2 ^ m : Nat) : ℤ) * b) :
          (ZMod (p * q))ˣ) : ZMod (p * q)).val := by
  have h := straddled_register_product_signed g gInv p q wE (ℓ + m) ℓ nM a b hp hq hpq hp2 hq2
    hg hInv (by rw [show ℓ + m - ℓ = m by omega]; exact hs) hcover ha hb
  rw [show ℓ + m - ℓ = m by omega] at h
  have hv := congrArg (fun z : ZMod (p * q) ↦ z.val) h
  unfold rresN
  simp only [eWin_window]
  simpa only [ZMod.val_natCast, Nat.mod_mod] using hv

/-- a sum over packed exponent words is a sum over the two reversed registers -/
theorem sum_range_packed {M : Type*} [AddCommMonoid M] (na nb : Nat) (φ : Nat → M) :
    ∑ e ∈ Finset.range (2 ^ (na + nb)), φ e =
      ∑ a ∈ Finset.range (2 ^ na), ∑ b ∈ Finset.range (2 ^ nb),
        φ (revN na a + 2 ^ na * revN nb b) := by
  rw [← Fin.sum_univ_eq_sum_range, ← (Fintype.sum_equiv (packedInputEquiv na nb)
    (fun ab ↦ φ (packedInputEquiv na nb ab).val) (fun e ↦ φ e.val) (fun _ ↦ rfl)),
    Fintype.sum_prod_type]
  simp only [packedInputEquiv_val]
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b : Fin (2 ^ nb),
    φ (revN na a + 2 ^ na * revN nb b.val)) (2 ^ na)]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  exact Fin.sum_univ_eq_sum_range (fun b ↦ φ (revN na a + 2 ^ na * revN nb b)) (2 ^ nb)

/-- the ideal machine word is the reference's basis word -/
theorem rtw_ideal_word {dim pb wb xw ctrl PL na nb : Nat} (hpw : pb + PL ≤ wb)
    (hwx : wb + PL ≤ xw) (hxc : xw + (na + nb) ≤ ctrl) (a b u w : Nat) (ha : a < 2 ^ na) :
    word dim (rtwN pb wb xw (na + nb) ctrl PL (a + 2 ^ na * b, u, w)) =
      f_to_vec dim (writeBits (strideWires (xw + na) 1 nb) b
        (writeBits (strideWires xw 1 na) a
          (writeBits (strideWires wb 1 PL) w
            (writeBits (strideWires pb 1 PL) u (update (fun _ ↦ false) ctrl true))))) := by
  unfold word
  apply f_to_vec_congr
  intro q _
  simp only [writeBits_one_apply, rtwN, testBit_setRegN, Nat.zero_testBit]
  rw [Nat.add_comm a, Nat.testBit_two_pow_mul_add b ha]
  split_ifs <;> first
    | rfl
    | omega
    | (congr 1; omega)
    | (rw [show q = ctrl by omega, Nat.sub_self, update_eq]; rfl)
    | (rw [update_neq _ _ _ _ (by omega)])

/-- the ideal runway family is the runway reference state -/
theorem rw_ideal_eq (dim P G cm g gInv p q wE nM pb wb xw ctrl ℓ m : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hg : g.Coprime (p * q)) (hInv : g * gInv % (p * q) = 1 % (p * q))
    (hs : 2 ^ m ≤ (p - 1) / 2 + (q - 1) / 2) (hcover : (ℓ + m) + ℓ ≤ nM * wE)
    (hpw : pb + P * (G + cm) ≤ wb) (hwx : wb + P * (G + cm) ≤ xw)
    (hxc : xw + ((ℓ + m) + ℓ) ≤ ctrl) :
    ∑ x ∈ ixSet (P * cm) ((ℓ + m) + ℓ),
      ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ)) •
        word dim (rtwN pb wb xw ((ℓ + m) + ℓ) ctrl (P * (G + cm))
          (idealT G cm P (p * q) (rresN (p * q) g gInv wE (ℓ + m) ((ℓ + m) + ℓ)) nM x)) =
      rwIdealKet (decide (nM % 2 = 1)) dim P G cm (p * q) pb wb xw g ℓ m
        ((p - 1) / 2 + (q - 1) / 2 - 2 ^ m) (update (fun _ ↦ false) ctrl true) hg := by
  set K := 2 ^ (P * cm) with hK
  set H : ℂ := (Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m) with hH
  set residue := fun ab : Nat × Nat ↦
    ((ZMod.unitOfCoprime g hg ^
      ((ab.1 : ℤ) - (((p - 1) / 2 + (q - 1) / 2 - 2 ^ m : Nat) : ℤ) * ab.2) :
      (ZMod (p * q))ˣ) : ZMod (p * q)).val with hres
  -- the running residue of a packed word
  have hr : ∀ a b, a < 2 ^ (ℓ + m) → b < 2 ^ ℓ →
      rresN (p * q) g gInv wE (ℓ + m) ((ℓ + m) + ℓ) nM
        (revN (ℓ + m) a + 2 ^ (ℓ + m) * revN ℓ b) = residue (a, b) := fun a b ha hb ↦
    rres_packed g gInv p q wE nM ℓ m a b hp hq hpq hp2 hq2 hg hInv hs hcover ha hb
  unfold rwIdealKet
  simp only [ixSet, Finset.sum_product]
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin (2 ^ (P * cm)), (1 / (K : Nat) : ℂ) •
    ∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ), H •
      f_to_vec dim (writeBits (strideWires (xw + (ℓ + m)) 1 ℓ) (revN ℓ b)
        (writeBits (strideWires xw 1 (ℓ + m)) (revN (ℓ + m) a)
          (writeBits (strideWires wb 1 (P * (G + cm)))
            (cosetEnc G cm P (p * q) (if decide (nM % 2 = 1) = true then residue (a, b) else 0)
              j.val)
            (writeBits (strideWires pb 1 (P * (G + cm)))
              (cosetEnc G cm P (p * q) (if decide (nM % 2 = 1) = true then 0 else residue (a, b))
                i) (update (fun _ ↦ false) ctrl true)))))) K]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (1 / (K : Nat) : ℂ) •
    ∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ), H •
      f_to_vec dim (writeBits (strideWires (xw + (ℓ + m)) 1 ℓ) (revN ℓ b)
        (writeBits (strideWires xw 1 (ℓ + m)) (revN (ℓ + m) a)
          (writeBits (strideWires wb 1 (P * (G + cm)))
            (cosetEnc G cm P (p * q) (if decide (nM % 2 = 1) = true then residue (a, b) else 0) j)
            (writeBits (strideWires pb 1 (P * (G + cm)))
              (cosetEnc G cm P (p * q) (if decide (nM % 2 = 1) = true then 0 else residue (a, b))
                i) (update (fun _ ↦ false) ctrl true)))))) K]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Finset.smul_sum]
  rw [sum_range_packed]
  refine Finset.sum_congr rfl (fun a ha ↦ ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun b hb ↦ ?_)
  rw [Finset.mem_range] at ha hb
  rw [smul_smul, show (1 / (K : Nat) : ℂ) * H =
    (1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ ((ℓ + m) + ℓ) by
      rw [hH, show 2 * ℓ + m = (ℓ + m) + ℓ by ring]]
  congr 1
  unfold idealT
  dsimp only
  rw [hr a b ha hb]
  rw [rtw_ideal_word (dim := dim) hpw hwx (by omega) (revN (ℓ + m) a) (revN ℓ b) _ _
    (revN_lt _ _)]
  by_cases hm : nM % 2 = 0
  · simp [hm]
  · have h1 : nM % 2 = 1 := by omega
    simp [h1]

/-! ### The amplitude and the one-sixteenth bound -/

theorem normSq_amp (Pcm n : Nat) :
    Complex.normSq ((1 / (2 ^ Pcm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ n) =
      1 / ((2 ^ Pcm * 2 ^ Pcm * 2 ^ n : Nat) : ℝ) := by
  have h2 : Complex.normSq (Real.sqrt 2 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_ofNat,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Complex.normSq_mul, map_pow, h2, Complex.normSq_div, Complex.normSq_one,
    Complex.normSq_natCast]
  push_cast
  field_simp
  rw [← mul_pow]
  norm_num

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_ideal_eq
