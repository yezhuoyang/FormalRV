import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwCount
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareIdealOutcome
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords

/-!
# The ideal runway state and its exponent band after the inverse QFT

In the ideal runway state both registers hold coset encodings `cosetEnc r a`, the value
`r + (a mod 2^cm)·N` with the runway digits `a >> cm`, every index equally weighted. This module
proves that the encoding is injective (`cosetEnc_inj`, `rw_active_coset_index_iff`), so the exponent
band's Born probabilities are the two-coset residue fibres (`rw_uniform_two_coset_band_probability`)
and the ideal state has the Ekerå–Håstad probability of the one-piece reference
(`rw_modular_coset_spectrum_probability`). For the reference input `rwIdealKet` it proves the
inverse QFT's output family and probability (`rw_parsed_iqft_coset_probability`) and a good-pair
probability of at least one eighth (`rw_ideal_iqft_selected_ge_eighth`).
-/

set_option autoImplicit false

/-! ## The ideal runway state: its exponent band after the inverse QFT

Both registers hold coset encodings `cosetEnc r a`: the value `r + (a mod 2^cm)·N` with the runway
digits `a >> cm`, every index `a < 2^(P·cm)` equally weighted. The encoding is injective, so the
exponent band's Born probabilities are the two-coset residue fibres, and the ideal state has the
Ekerå–Håstad probability of the one-piece reference. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway
open scoped BigOperators Classical
open Matrix
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetReadout (two_words_index_iff coset_word_eq_iff
  write_band_index_iff write_band_pattern_iff)
open FormalRV.QParamSpec.BasisBandFibreProbability (bandReadsProb_eq_finite_fibre_sum)
open FormalRV.QParamSpec.BasisCosetBornProbability (uniform_two_index_fibres)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.SharedGadgets.HoareCosetIQFT (parsed_matrix_uniform_coset_family
  modular_residue_fibres)
open FormalRV.Audit.SharedGadgets.HoareIdealOutcome (packed_nonzero_good_event_ge_eighth)
open FormalRV.Audit.SharedGadgets.SemanticProof (giqftCom)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (ehProb)
open FormalRV.QParamSpec (revN)

/-! ### The coset encoding is injective -/

theorem coset_value_lt {P G cm N r j : Nat} (hcap : N ≤ 2 ^ (P * G)) (hr : r < N)
    (hj : j < 2 ^ cm) : r + j * N < 2 ^ (P * G + cm) := by
  have h1 : (j + 1) * N ≤ 2 ^ cm * N := Nat.mul_le_mul_right N hj
  have h2 : 2 ^ cm * N ≤ 2 ^ cm * 2 ^ (P * G) := Nat.mul_le_mul_left _ hcap
  have h3 : 2 ^ cm * 2 ^ (P * G) = 2 ^ (P * G + cm) := by rw [← pow_add, Nat.add_comm]
  have h4 : (j + 1) * N = j * N + N := by ring
  omega

theorem cosetEnc_inj {G cm P N r r' a a' : Nat} (hP : 0 < P) (hcap : N ≤ 2 ^ (P * G))
    (hr : r < N) (hr' : r' < N) (ha : a < 2 ^ (P * cm)) (ha' : a' < 2 ^ (P * cm)) :
    cosetEnc G cm P N r a = cosetEnc G cm P N r' a' ↔ r = r' ∧ a = a' := by
  constructor
  · intro h
    unfold cosetEnc at h
    obtain ⟨h1, h2⟩ := rwEnc_inj hP (coset_value_lt hcap hr (Nat.mod_lt _ (Nat.two_pow_pos _)))
      (coset_value_lt hcap hr' (Nat.mod_lt _ (Nat.two_pow_pos _))) (ix_digits ha) (ix_digits ha') h
    obtain ⟨rfl, h3⟩ := (coset_word_eq_iff N r r' _ _ hr hr').mp h1
    refine ⟨rfl, ?_⟩
    have e1 := Nat.mod_add_div a (2 ^ cm)
    have e2 := Nat.mod_add_div a' (2 ^ cm)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h2
    rw [← e1, ← e2, h3, h2]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- two coset-encoded registers determine the residue and both indices -/
theorem rw_active_coset_index_iff (activeHigh : Bool)
    (dim P G cm N pBase wBase r r' i j i' j' : Nat) (bg : Nat → Bool) (hP : 0 < P)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hfit : wBase + P * (G + cm) ≤ dim)
    (hcap : N ≤ 2 ^ (P * G)) (hr : r < N) (hr' : r' < N)
    (hi : i < 2 ^ (P * cm)) (hj : j < 2 ^ (P * cm)) (hi' : i' < 2 ^ (P * cm))
    (hj' : j' < 2 ^ (P * cm)) :
    funbool_to_nat dim
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then r else 0) j)
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else r) i) bg)) =
      funbool_to_nat dim
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then r' else 0) j')
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else r') i') bg)) ↔
      r = r' ∧ i = i' ∧ j = j' := by
  have hN : 0 < N := by omega
  rw [two_words_index_iff dim (P * (G + cm)) pBase wBase _ _ _ _ bg hsep hfit (cosetEnc_lt _ _ _ _
      _ _)
    (cosetEnc_lt _ _ _ _ _ _) (cosetEnc_lt _ _ _ _ _ _) (cosetEnc_lt _ _ _ _ _ _)]
  cases activeHigh
  · simp only [Bool.false_eq_true, ite_false]
    rw [cosetEnc_inj hP hcap hr hr' hi hi', cosetEnc_inj hP hcap hN hN hj hj']
    tauto
  · simp only [ite_true]
    rw [cosetEnc_inj hP hcap hN hN hi hi', cosetEnc_inj hP hcap hr hr' hj hj']
    tauto

theorem rw_exponent_active_coset_index_iff (activeHigh : Bool)
    (dim P G cm N pBase wBase EW n r r' i j i' j' v v' : Nat) (bg : Nat → Bool) (hP : 0 < P)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + n ≤ dim) (hcap : N ≤ 2 ^ (P * G)) (hr : r < N) (hr' : r' < N)
    (hi : i < 2 ^ (P * cm)) (hj : j < 2 ^ (P * cm)) (hi' : i' < 2 ^ (P * cm))
    (hj' : j' < 2 ^ (P * cm)) (hv : v < 2 ^ n) (hv' : v' < 2 ^ n) :
    funbool_to_nat dim (writeBits (strideWires EW 1 n) v
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then r else 0) j)
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else r) i) bg))) =
      funbool_to_nat dim (writeBits (strideWires EW 1 n) v'
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then r' else 0) j')
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else r') i') bg))) ↔
      v = v' ∧ r = r' ∧ i = i' ∧ j = j' := by
  have hoff (x y k : Nat) : writeBits (strideWires wBase 1 (P * (G + cm))) y
      (writeBits (strideWires pBase 1 (P * (G + cm))) x bg) (EW + k) = bg (EW + k) := by
    rw [writeBits_stride_off wBase 1 y (P * (G + cm)) _ (EW + k) (fun t ht h ↦ by omega),
      writeBits_stride_off pBase 1 x (P * (G + cm)) bg (EW + k) (fun t ht h ↦ by omega)]
  rw [write_band_index_iff dim EW n v v' _ _ hfit hv hv' (fun k _ ↦ by rw [hoff, hoff]),
    rw_active_coset_index_iff activeHigh dim P G cm N pBase wBase r r' i j i' j' bg hP hsep
      (by omega) hcap hr hr' hi hj hi' hj']

/-! ### The exponent band's Born probabilities -/

/-- the exponent marginal of two uniformly populated coset-encoded registers is the residue
fibre probability -/
theorem rw_uniform_two_coset_band_probability {ι : Type} (activeHigh : Bool)
    (dim P G cm N pBase wBase EW n v : Nat) (bg : Nat → Bool) (hP : 0 < P)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + n ≤ dim) (hcap : N ≤ 2 ^ (P * G)) (hv : v < 2 ^ n)
    (S : Finset ι) (α : ι → ℂ) (read : ι → Fin (2 ^ n)) (residue : ι → Fin N) :
    let basis := fun a : ι × Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm)) ↦
      writeBits (strideWires EW 1 n) (read a.1).val
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then (residue a.1).val else 0) a.2.2.val)
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else (residue a.1).val) a.2.1.val) bg))
    bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) v
        (superOf dim (S.product Finset.univ) (fun a ↦ α a.1 / (2 ^ (P * cm) : Nat)) basis) =
      ∑ z : Fin N, ((Complex.normSq (∑ a ∈ S.filter (fun a ↦ (read a).val = v),
        (if residue a = z then (1 : ℂ) else 0) * α a) : ℝ) : ℂ) := by
  classical
  dsimp only
  rw [bandReadsProb_eq_finite_fibre_sum dim _ v (S.product Finset.univ)
    (fun a ↦ α a.1 / (2 ^ (P * cm) : Nat)) _ (fun a ↦ (read a.1).val)
    (fun a ↦ (residue a.1, a.2.1, a.2.2))
    (fun w hw ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hi
      omega)
    (fun a _ ↦ write_band_pattern_iff EW n (read a.1).val v _ (read a.1).isLt hv)
    (fun a _ b _ ↦ by
      simpa only [Prod.mk.injEq, Fin.val_inj] using
        rw_exponent_active_coset_index_iff activeHigh dim P G cm N pBase wBase EW n
          (residue a.1).val (residue b.1).val a.2.1.val a.2.2.val b.2.1.val b.2.2.val
          (read a.1).val (read b.1).val bg hP hsep hbefore hfit hcap (residue a.1).isLt
          (residue b.1).isLt a.2.1.isLt a.2.2.isLt b.2.1.isLt b.2.2.isLt (read a.1).isLt
          (read b.1).isLt)]
  have hf : (S.product (Finset.univ : Finset (Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm))))).filter
      (fun a ↦ (read a.1).val = v) = (S.filter (fun a ↦ (read a).val = v)).product
        (Finset.univ : Finset (Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm)))) := by
    ext a
    simp
  rw [hf]
  exact_mod_cast uniform_two_index_fibres (2 ^ (P * cm)) (by positivity)
    (S.filter (fun a ↦ (read a).val = v)) α residue

/-- a finite output spectrum entangled with two uniform coset-encoded registers has the
residue fibre marginal -/
theorem rw_coset_spectrum_probability {ι ο : Type} [Fintype ο] [DecidableEq ο]
    (activeHigh : Bool) (dim P G cm N pBase wBase EW n : Nat) (bg : Nat → Bool) (hP : 0 < P)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + n ≤ dim) (hcap : N ≤ 2 ^ (P * G))
    (S : Finset ι) (α : ι → ο → ℂ) (read : ο → Fin (2 ^ n))
    (hread : Function.Injective read) (residue : ι → Fin N) (out : ο) :
    let basis := fun a : (ι × ο) × Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm)) ↦
      writeBits (strideWires EW 1 n) (read a.1.2).val
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then (residue a.1.1).val else 0) a.2.2.val)
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else (residue a.1.1).val) a.2.1.val) bg))
    bandReadsProb dim ((List.range n).map (fun i ↦ EW + i)) (read out).val
        (superOf dim ((S.product Finset.univ).product Finset.univ)
          (fun a ↦ α a.1.1 a.1.2 / (2 ^ (P * cm) : Nat)) basis) =
      ∑ z : Fin N, ((Complex.normSq (∑ a ∈ S,
        (if residue a = z then (1 : ℂ) else 0) * α a out) : ℝ) : ℂ) := by
  dsimp only
  rw [rw_uniform_two_coset_band_probability (ι := ι × ο) activeHigh dim P G cm N pBase wBase EW n
    (read out).val bg hP hsep hbefore hfit hcap (read out).isLt (S.product Finset.univ)
    (fun a ↦ α a.1 a.2) (fun a ↦ read a.2) (fun a ↦ residue a.1)]
  apply Finset.sum_congr rfl
  intro z _
  congr 2
  simp only [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product, Fin.val_inj,
    hread.eq_iff]
  simp

/-- the modular Fourier state on the runway registers has the Ekerå–Håstad probability -/
theorem rw_modular_coset_spectrum_probability (activeHigh : Bool)
    (dim P G cm N pBase wBase EW g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hd : d < 2 ^ m) (hP : 0 < P)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N ≤ 2 ^ (P * G))
    (out : Fin (2 ^ ((ℓ + m) + ℓ))) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let residue := fun ab : Nat × Nat ↦
      (⟨((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) :
        ZMod N).val, ZMod.val_lt _⟩ : Fin N)
    let α := fun (ab : Nat × Nat) (v : Fin (2 ^ ((ℓ + m) + ℓ))) ↦
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * ((v.val % 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ (ℓ + m) +
          (ab.2 : ℝ) * ((v.val / 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
            Complex.I) /
            (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
    let basis := fun a : ((Nat × Nat) × Fin (2 ^ ((ℓ + m) + ℓ))) ×
        Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm)) ↦
      writeBits (strideWires EW 1 ((ℓ + m) + ℓ)) a.1.2.val
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then (residue a.1.1).val else 0) a.2.2.val)
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else (residue a.1.1).val) a.2.1.val) bg))
    bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) out.val
        (superOf dim ((pairs.product Finset.univ).product Finset.univ)
          (fun a ↦ α a.1.1 a.1.2 / (2 ^ (P * cm) : Nat)) basis) =
      ((ehProb ℓ m d (out.val % 2 ^ (ℓ + m)) (out.val / 2 ^ (ℓ + m)) : ℝ) : ℂ) := by
  intro pairs residue α basis
  trans ∑ z : Fin N, ((Complex.normSq (∑ a ∈ pairs,
    (if residue a = z then (1 : ℂ) else 0) * α a out) : ℝ) : ℂ)
  · simpa only [id, basis] using
      rw_coset_spectrum_probability activeHigh dim P G cm N pBase wBase EW ((ℓ + m) + ℓ)
        bg hP hsep hbefore hfit hcap pairs α id Function.injective_id residue out
  have h := modular_residue_fibres g N ℓ m d (out.val % 2 ^ (ℓ + m))
    (out.val / 2 ^ (ℓ + m)) hg hN hd hguard
  dsimp only at h
  norm_cast
  simpa only [pairs, residue, α, Fin.ext_iff, apply_ite, Nat.cast_one, Nat.cast_zero] using h

/-! ### The runway reference state and its inverse QFT -/

/-- the reference input: both registers coset-encoded, every index equally weighted, the
exponent band written as the source's within-register reversal -/
noncomputable def rwIdealKet (activeHigh : Bool)
    (dim P G cm N pBase wBase EW g ℓ m d : Nat) (bg : Nat → Bool) (hg : g.Coprime N) :=
    let residue := fun ab : Nat × Nat ↦
      ((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) : ZMod N).val
    let background := fun (ab : Nat × Nat) (ij : Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm))) ↦
      writeBits (strideWires wBase 1 (P * (G + cm)))
        (cosetEnc G cm P N (if activeHigh then residue ab else 0) ij.2.val)
        (writeBits (strideWires pBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then 0 else residue ab) ij.1.val) bg)
    ∑ ij : Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm)), (1 / (2 ^ (P * cm) : Nat) : ℂ) •
      (∑ a ∈ Finset.range (2 ^ (ℓ + m)), ∑ b ∈ Finset.range (2 ^ ℓ),
        (Real.sqrt 2 / 2 : ℂ) ^ (2 * ℓ + m) •
          f_to_vec dim (writeBits (strideWires (EW + (ℓ + m)) 1 ℓ) (revN ℓ b)
            (writeBits (strideWires EW 1 (ℓ + m)) (revN (ℓ + m) a) (background (a, b) ij))))

/-- the maintained inverse QFT on the runway reference: the indexed output family -/
theorem rw_parsed_iqft_coset_output (activeHigh : Bool)
    (dim P G cm N pBase wBase EW we nm g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim)
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ) :
    let pairs := (Finset.range (2 ^ (ℓ + m))).product (Finset.range (2 ^ ℓ))
    let residue := fun ab : Nat × Nat ↦
      (⟨((ZMod.unitOfCoprime g hg ^ ((ab.1 : ℤ) - (d : ℤ) * ab.2) : (ZMod N)ˣ) :
        ZMod N).val, ZMod.val_lt _⟩ : Fin N)
    let α := fun (ab : Nat × Nat) (v : Fin (2 ^ ((ℓ + m) + ℓ))) ↦
      Complex.exp (((-(2 * Real.pi *
        ((ab.1 : ℝ) * ((v.val % 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ (ℓ + m) +
          (ab.2 : ℝ) * ((v.val / 2 ^ (ℓ + m) : Nat) : ℝ) / (2 : ℝ) ^ ℓ)) : ℝ) : ℂ) *
            Complex.I) / (((2 : ℝ) ^ (2 * ℓ + m)) : ℂ)
    let basis := fun a : ((Nat × Nat) × Fin (2 ^ ((ℓ + m) + ℓ))) ×
        Fin (2 ^ (P * cm)) × Fin (2 ^ (P * cm)) ↦
      writeBits (strideWires EW 1 ((ℓ + m) + ℓ)) a.1.2.val
        (writeBits (strideWires wBase 1 (P * (G + cm)))
          (cosetEnc G cm P N (if activeHigh then (residue a.1.1).val else 0) a.2.2.val)
          (writeBits (strideWires pBase 1 (P * (G + cm)))
            (cosetEnc G cm P N (if activeHigh then 0 else (residue a.1.1).val) a.2.1.val) bg))
    let ψ := rwIdealKet activeHigh dim P G cm N pBase wBase EW g ℓ m d bg hg
    c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ) =
      superOf dim ((pairs.product Finset.univ).product Finset.univ)
        (fun a ↦ α a.1.1 a.1.2 / (2 ^ (P * cm) : Nat)) basis := by
  intro pairs residue α basis ψ
  rw [FormalRV.Audit.SharedGadgets.SemanticProof.c_eval_giqftCom,
    FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]
  have hket := parsed_matrix_uniform_coset_family dim we EW nm ℓ m (P * cm)
    (fun a b ij ↦ writeBits (strideWires wBase 1 (P * (G + cm)))
      (cosetEnc G cm P N (if activeHigh then (residue (a, b)).val else 0) ij.2.val)
      (writeBits (strideWires pBase 1 (P * (G + cm)))
        (cosetEnc G cm P N (if activeHigh then 0 else (residue (a, b)).val) ij.1.val) bg))
    hwe hna hmod hsize hℓ hfit
  convert congrArg (fun v ↦ v * vᴴ) hket using 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ψ, rwIdealKet, residue]

/-- the maintained inverse QFT on the runway reference has the Ekerå–Håstad probability -/
theorem rw_parsed_iqft_coset_probability (activeHigh : Bool)
    (dim P G cm N pBase wBase EW we nm g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hd : d < 2 ^ m) (hP : 0 < P)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N ≤ 2 ^ (P * G))
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ)
    (out : Fin (2 ^ ((ℓ + m) + ℓ))) :
    let ψ := rwIdealKet activeHigh dim P G cm N pBase wBase EW g ℓ m d bg hg
    bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) out.val
        (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ)) =
      ((ehProb ℓ m d (out.val % 2 ^ (ℓ + m)) (out.val / 2 ^ (ℓ + m)) : ℝ) : ℂ) := by
  dsimp only
  rw [rw_parsed_iqft_coset_output activeHigh dim P G cm N pBase wBase EW we nm g ℓ m d
    bg hg hfit hwe hna hmod hsize hℓ]
  exact rw_modular_coset_spectrum_probability activeHigh dim P G cm N pBase wBase EW
    g ℓ m d bg hg hN hd hP hguard hsep hbefore hfit hcap out

/-- the ideal runway state's nonzero good-pair probability after the inverse QFT is at
least one eighth -/
theorem rw_ideal_iqft_selected_ge_eighth (activeHigh : Bool)
    (dim P G cm N pBase wBase EW we nm g ℓ m d : Nat) [NeZero N]
    (bg : Nat → Bool) (hg : g.Coprime N) (hN : 1 < N) (hP : 0 < P)
    (hd0 : 0 < d) (hd : d < 2 ^ m) (hm : 2 ≤ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hsep : pBase + P * (G + cm) ≤ wBase) (hbefore : wBase + P * (G + cm) ≤ EW)
    (hfit : EW + ((ℓ + m) + ℓ) ≤ dim) (hcap : N ≤ 2 ^ (P * G))
    (hwe : 0 < we) (hna : 0 < ℓ + m) (hmod : (ℓ + m) % we = 0)
    (hsize : nm * we = (ℓ + m) + ℓ) (hℓ : 0 < ℓ) :
    let ψ := rwIdealKet activeHigh dim P G cm N pBase wBase EW g ℓ m d bg hg
    (1 / 8 : ℝ) ≤ ∑ v ∈ Finset.range (2 ^ ((ℓ + m) + ℓ)),
      if EHGoodPair m ℓ d (bitWord (Nat.testBit v) (ℓ + m))
          (bitWord (fun i ↦ Nat.testBit v ((ℓ + m) + i)) ℓ) ∧
            bitWord (Nat.testBit v) (ℓ + m) ≠ 0
      then (bandReadsProb dim ((List.range ((ℓ + m) + ℓ)).map (fun i ↦ EW + i)) v
        (c_eval (giqftCom dim we EW nm (ℓ + m)) (ψ * ψᴴ))).re else 0 := by
  intro ψ
  have h := packed_nonzero_good_event_ge_eighth ℓ m d hℓ hm hd0 hd
  convert h using 1
  apply Finset.sum_congr rfl
  intro v hv
  have hp := rw_parsed_iqft_coset_probability activeHigh dim P G cm N pBase wBase EW
    we nm g ℓ m d bg hg hN hd hP hguard hsep hbefore hfit hcap hwe hna hmod hsize hℓ
      ⟨v, Finset.mem_range.mp hv⟩
  dsimp only at hp
  split_ifs
  · exact congrArg Complex.re hp
  · rfl

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.rw_ideal_iqft_selected_ge_eighth
