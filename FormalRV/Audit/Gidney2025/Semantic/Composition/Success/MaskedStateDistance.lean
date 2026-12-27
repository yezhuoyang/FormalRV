import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.AccumulatorDeviation
import FormalRV.Shor.Program.Gidney2025ResidueInterval
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap

/-!
# Masked state against the ideal masked state (theorem T5)

This module proves theorem T5 of finding S2, stage 6: the masked state the program holds after the
approximate modexp is close to the ideal masked state. `wordKet u e` is that state when the accumulator
holds the word `e`: the uniform superposition over the exponent `y < 2^m` and the mask value
`s < 2^maskBits` of the labels `|y⟩|e (y, s)⟩` (`TopStart.start_inv` is this family at `e = eA`).
`wordDist u e e'` is the squared distance of two such states, and `wordDist_eA_eI_le` and
`wordDist_eA_eI_le_of_top` bound it by `2δ/W` for the program's word `eA` and the ideal word `eI`.

## The bound

For each exponent `y` both `eA` and `eI` are `(s + const_y)` modulo `trunc`, so the two states are
supported, exponent by exponent, on two cyclic intervals of `W = 2^maskBits` words whose starts are
within cyclic distance `δ = accDelta u` (T4); the intervals differ in at most `2δ` words
(`Gidney2025ResidueInterval`), and each label weighs `1/(2^m · W)`. Hence
`wordDist u (eA T u) (eI u) ≤ 2δ/W`. `wordDist_le_of_offsets` is the same bound on words alone, with no
program object: it needs the mask to fit the modulus (`2^maskBits ≤ T`, conjunct 11 of the `requires`,
decoded by `mask_fits_of_top`), so that distinct mask values give distinct labels, and the modulus to fit
the accumulator rail.

## Hypotheses

`wordDist_eA_eI_le` reads the parsed `requires` and carries the reconstruction law `CrtUnits` as a
hypothesis, as `eA_near_eI_of_crtUnits` does. `wordDist_eA_eI_le_of_top` has no hypothesis besides the
parsed `requires`: the law is its 65th conjunct (finding S12, `AccumulatorDeviation.crtUnits_of_top`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open HoareDlogTables (Tables)
open scoped BigOperators symmDiff
open Finset
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)
open OnePrimeFramed (conj holds_conj)
open PrimesFramed (pre)
open HoareResidueReconstruction (CrtUnits)
open FormalRV.Shor.Program.Gidney2025Residue (devNum devNum_mod_left devNum_mod_right
  devNum_add_left cycInterval mem_cycInterval cycInterval_injOn card_symmDiff_cycInterval_le)

/-- The masked state that holds the word `e`: the uniform superposition over the exponent `y`
and the mask value `s` of the labels `|y⟩|e (y, s)⟩`, each with the amplitude `c0`. -/
noncomputable def wordKet (u : String → Nat) (e : Nat × Nat → Nat) :
    Matrix (Fin (2 ^ u "dim")) (Fin 1) ℂ :=
  ∑ x ∈ PrimesFramed.SxQ u, c0 u • f_to_vec (u "dim") (L2 u x.1 (e x))

/-- The squared distance of two masked states. -/
noncomputable def wordDist (u : String → Nat) (e e' : Nat × Nat → Nat) : ℝ :=
  ∑ i, Complex.normSq (wordKet u e i 0 - wordKet u e' i 0)

/-- the basis index of the label `|y⟩|e⟩` -/
def lidx (u : String → Nat) (y e : Nat) : Fin (2 ^ u "dim") :=
  ⟨funbool_to_nat (u "dim") (L2 u y e), funbool_to_nat_lt _ _⟩

/-- a label reads its exponent on the exponent band -/
theorem L2_exp (u : String → Nat) (y e k : Nat) (hk : k < u "m") :
    L2 u y e (u "expBase" + k) = y.testBit k := by
  unfold L2
  rw [ite_eq_left ⟨by omega, by omega⟩, show u "expBase" + k - u "expBase" = k by omega]

/-- a label reads its word on the accumulator rail -/
theorem L2_acc (u : String → Nat) (N : TopNum u) (y e k : Nat) (hk : k < u "f" + 1) :
    L2 u y e (u "accBase" + (3 * k + 1)) = e.testBit k := by
  have hed := N.expDlog; have hda := N.dlogAcc
  unfold L2
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega, by omega⟩,
    show (u "accBase" + (3 * k + 1) - u "accBase") / 3 = k by omega]

/-- a label holds its exponent and its accumulator word: the index is injective on exponents of
`m` bits and words of `f + 1` bits -/
theorem lidx_inj (u : String → Nat) (N : TopNum u) {y y' e e' : Nat} (hy : y < 2 ^ u "m")
    (hy' : y' < 2 ^ u "m") (he : e < 2 ^ (u "f" + 1)) (he' : e' < 2 ^ (u "f" + 1))
    (h : lidx u y e = lidx u y' e') : y = y' ∧ e = e' := by
  have hed := N.expDlog; have hda := N.dlogAcc; have hdd := N.dlogDim; have had := N.accDim
  have hb := funbool_to_nat_agree (u "dim") _ _ (congrArg Fin.val h)
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < u "m"
    · have := hb (u "expBase" + k) (by omega)
      rwa [L2_exp u y e k hk, L2_exp u y' e' k hk] at this
    · have h2 : 2 ^ u "m" ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy h2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy' h2)]
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < u "f" + 1
    · have := hb (u "accBase" + (3 * k + 1)) (by omega)
      rwa [L2_acc u N y e k hk, L2_acc u N y' e' k hk] at this
    · have h2 : 2 ^ (u "f" + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le he h2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le he' h2)]

/-- the labels a masked state is supported on -/
noncomputable def wordSupp (u : String → Nat) (e : Nat × Nat → Nat) :
    Finset (Fin (2 ^ u "dim")) :=
  (PrimesFramed.SxQ u).image fun x => lidx u x.1 (e x)

/-- a masked state whose members have distinct labels is the constant `c0` on its support -/
theorem wordKet_apply (u : String → Nat) (e : Nat × Nat → Nat)
    (hinj : Set.InjOn (fun x : Nat × Nat => lidx u x.1 (e x)) (PrimesFramed.SxQ u : Set (Nat × Nat)))
    (i : Fin (2 ^ u "dim")) :
    wordKet u e i 0 = if i ∈ wordSupp u e then c0 u else 0 := by
  have hterm : wordKet u e i 0 = ∑ x ∈ PrimesFramed.SxQ u, if lidx u x.1 (e x) = i then c0 u else 0 := by
    unfold wordKet
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_apply, f_to_vec_apply, smul_eq_mul]
    by_cases hx : lidx u x.1 (e x) = i
    · rw [ite_eq_left hx, ite_eq_left (by rw [← hx]; rfl), mul_one]
    · rw [ite_eq_right hx, ite_eq_right (fun h' => hx (Fin.ext h'.symm)), mul_zero]
  rw [hterm]
  split_ifs with hi
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    rw [sum_eq_single_of_mem x hx (fun z hz hne => ite_eq_right fun h' => hne (hinj hz hx h')),
      ite_eq_left rfl]
  · exact sum_eq_zero fun x hx => ite_eq_right fun h' => hi (mem_image.mpr ⟨x, hx, h'⟩)

/-- the weight of one member of the masked state -/
theorem normSq_c0 (u : String → Nat) :
    Complex.normSq (c0 u) = 1 / ((2 : ℝ) ^ u "m" * (2 : ℝ) ^ u "maskBits") := by
  have h2 : Complex.normSq (Real.sqrt 2 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_ofNat,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold c0
  rw [Complex.normSq_div, map_pow, h2, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity)]
  rw [one_div, inv_pow, one_div, mul_inv, div_eq_mul_inv]

section words
variable (u : String → Nat) (N : TopNum u) (T δ : Nat) (a b : Nat → Nat)
include N

/-- **The masked-state distance, on words.** Two masked states whose words are
`(s + a y) mod T` and `(s + b y) mod T`, with the offsets `a y` and `b y` within cyclic distance
`δ` modulo `T` for every exponent `y`, are at squared distance at most `2δ/W`, `W = 2^maskBits`
the number of mask values. The mask must fit the modulus (`W ≤ T`: distinct mask values give
distinct words) and the modulus the accumulator (`T ≤ 2^(f+1)`). -/
theorem wordDist_le_of_offsets (hT : 0 < T) (hWT : 2 ^ u "maskBits" ≤ T)
    (hTf : T ≤ 2 ^ (u "f" + 1))
    (hab : ∀ y < 2 ^ u "m", devNum T (a y) (b y) ≤ δ) :
    wordDist u (fun x => (x.2 + a x.1) % T) (fun x => (x.2 + b x.1) % T) ≤
      2 * (δ : ℝ) / (2 : ℝ) ^ u "maskBits" := by
  -- distinct members have distinct labels
  have hinj : ∀ o : Nat → Nat, Set.InjOn
      (fun x : Nat × Nat => lidx u x.1 ((fun x : Nat × Nat => (x.2 + o x.1) % T) x))
      (PrimesFramed.SxQ u : Set (Nat × Nat)) := by
    intro o x hx x' hx' h
    obtain ⟨hx1, hx2⟩ := mem_product.mp (mem_coe.mp hx)
    obtain ⟨hx1', hx2'⟩ := mem_product.mp (mem_coe.mp hx')
    have hlt : ∀ z : Nat, z % T < 2 ^ (u "f" + 1) := fun z => (Nat.mod_lt z hT).trans_le hTf
    obtain ⟨h1, h2⟩ := lidx_inj u N (mem_range.mp hx1) (mem_range.mp hx1') (hlt _) (hlt _) h
    have h3 : x.2 = x'.2 := by
      refine cycInterval_injOn T (2 ^ u "maskBits") (o x.1) hWT (mem_coe.mpr hx2)
        (mem_coe.mpr hx2') ?_
      show (x.2 + o x.1) % T = (x'.2 + o x.1) % T
      rw [h2, h1]
    exact Prod.ext h1 h3
  -- the supports differ, exponent by exponent, in the two intervals' difference
  have hsub : wordSupp u (fun x => (x.2 + a x.1) % T) ∆ wordSupp u (fun x => (x.2 + b x.1) % T) ⊆
      (range (2 ^ u "m")).biUnion fun y =>
        (cycInterval T (2 ^ u "maskBits") (a y) ∆ cycInterval T (2 ^ u "maskBits") (b y)).image
          (lidx u y) := by
    have side : ∀ o o' : Nat → Nat, ∀ i,
        i ∈ wordSupp u (fun x => (x.2 + o x.1) % T) →
        i ∉ wordSupp u (fun x => (x.2 + o' x.1) % T) →
        ∃ y < 2 ^ u "m", ∃ w, (w ∈ cycInterval T (2 ^ u "maskBits") (o y) ∧
          w ∉ cycInterval T (2 ^ u "maskBits") (o' y)) ∧ lidx u y w = i := by
      intro o o' i hi hn
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨hx1, hx2⟩ := mem_product.mp hx
      refine ⟨x.1, mem_range.mp hx1, _, ⟨(mem_cycInterval _ _ _ _).mpr ⟨x.2, mem_range.mp hx2, rfl⟩,
        fun hw => hn ?_⟩, rfl⟩
      obtain ⟨s, hs, hse⟩ := (mem_cycInterval _ _ _ _).mp hw
      refine mem_image.mpr ⟨(x.1, s), mem_product.mpr ⟨hx1, mem_range.mpr hs⟩, ?_⟩
      show lidx u x.1 ((s + o' x.1) % T) = _
      rw [hse]
    intro i hi
    rw [mem_biUnion]
    rcases mem_symmDiff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨y, hy, w, ⟨hw1, hw2⟩, rfl⟩ := side a b i h1 h2
      exact ⟨y, mem_range.mpr hy, mem_image.mpr ⟨w, mem_symmDiff.mpr (Or.inl ⟨hw1, hw2⟩), rfl⟩⟩
    · obtain ⟨y, hy, w, ⟨hw1, hw2⟩, rfl⟩ := side b a i h1 h2
      exact ⟨y, mem_range.mpr hy, mem_image.mpr ⟨w, mem_symmDiff.mpr (Or.inr ⟨hw1, hw2⟩), rfl⟩⟩
  have hcard : (wordSupp u (fun x => (x.2 + a x.1) % T) ∆
      wordSupp u (fun x => (x.2 + b x.1) % T)).card ≤ 2 ^ u "m" * (2 * δ) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ y ∈ range (2 ^ u "m"), ((cycInterval T (2 ^ u "maskBits") (a y) ∆
            cycInterval T (2 ^ u "maskBits") (b y)).image (lidx u y)).card
        ≤ ∑ _y ∈ range (2 ^ u "m"), 2 * δ := sum_le_sum fun y hy =>
          card_image_le.trans ((card_symmDiff_cycInterval_le T _ (a y) (b y) hT).trans
            (Nat.mul_le_mul_left 2 (hab y (mem_range.mp hy))))
      _ = 2 ^ u "m" * (2 * δ) := by rw [sum_const, card_range, smul_eq_mul]
  unfold wordDist
  rw [FormalRV.QParamSpec.BasisPermutationOverlap.sum_normSq_sub_eq_card_symmDiff _ _
    (wordKet u _) (wordKet u _) (c0 u) (wordKet_apply u _ (hinj a)) (wordKet_apply u _ (hinj b)),
    normSq_c0]
  have hm : (0 : ℝ) < (2 : ℝ) ^ u "m" := by positivity
  have hW : (0 : ℝ) < (2 : ℝ) ^ u "maskBits" := by positivity
  have hc : ((wordSupp u (fun x => (x.2 + a x.1) % T) ∆
      wordSupp u (fun x => (x.2 + b x.1) % T)).card : ℝ) ≤ (2 : ℝ) ^ u "m" * (2 * δ) := by
    exact_mod_cast hcard
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hW]
  nlinarith

end words

section top
variable (FL : Nat) (c : Ctx) (T : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTab : T.At c)
  (hr : SProp'.holds gDefs FL c trow.requires)
include hu hr

omit hTab in
/-- The `requires` conjuncts `2^maskBits ≤ trunc ∧ trunc ≤ 2^f` and `1 ≤ Mtrunc(modN, shT)`,
`trunc = Mtrunc(modN, shT)`, decoded: the mask fits the accumulator modulus, which is positive
and fits the accumulator. -/
theorem mask_fits_of_top (hFL : 1 ≤ FL) :
    0 < u "trunc" ∧ 2 ^ u "maskBits" ≤ u "trunc" ∧ u "trunc" ≤ 2 ^ u "f" := by
  obtain ⟨F, rfl⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have hg : SProp'.holds gDefs (F + 1) c gTopReq.requires := trow_requires ▸ hr
  have V (s : String) := valN_var gDefs (F + 1) c s (u s) (hu s)
  refine ⟨?_, ?_, ?_⟩
  · rw [HoareMaskAdmission.trunc_eq_of_top F c u hu hg]
    exact HoareMaskAdmission.mtrunc_pos_of_top F c u hu hg
  · exact le_of_holds _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (V "maskBits"))
      (V "trunc") (holds_conj _ _ _ 11 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (V "trunc")
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (V "f")) (holds_conj _ _ _ 12 _ hr)

include hTab

/-- **T5 with the reconstruction law as a hypothesis.** Under the parsed `requires` of
`gidney2025` and the reconstruction law `CrtUnits`, the masked state the program holds after the
approximate modexp (word `eA`) and the ideal masked state (word `eI`) are at squared distance at
most `2δ/W`: `δ = accDelta u` the deviation budget of T4, `W = 2^maskBits` the number of mask
values. -/
theorem wordDist_eA_eI_le (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL)
    (hcrt : CrtUnits T (u "P")) :
    wordDist u (eA T u) (eI u) ≤ 2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits" := by
  have N := top_num FL c u hu hr
  obtain ⟨hT, hWT, hTf⟩ := mask_fits_of_top FL c u hu hr (by omega)
  obtain ⟨F, hF⟩ : ∃ F, FL = F + 1 := ⟨FL - 1, by omega⟩
  have htr : u "trunc" = u "modN" / 2 ^ u "shT" :=
    HoareMaskAdmission.trunc_eq_of_top F c u hu (hF ▸ trow_requires ▸ hr)
  have hab : ∀ y < 2 ^ u "m", devNum (u "trunc") (pre T (uA u) (u "P") y)
      (fExact u y / 2 ^ u "shT") ≤ accDelta u := by
    intro y hy
    have h := eA_near_eI_of_crtUnits FL c T u hu hTab hr hFL hcrt y hy 0
    unfold eA eI tModN at h
    rw [← htr, devNum_mod_left, devNum_mod_right, devNum_add_left] at h
    exact h
  have key := wordDist_le_of_offsets u N (u "trunc") (accDelta u) (pre T (uA u) (u "P"))
    (fun y => fExact u y / 2 ^ u "shT") hT hWT
    (hTf.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) hab
  have hI : eI u = fun x => (x.2 + fExact u x.1 / 2 ^ u "shT") % u "trunc" := by
    funext x; rw [eI, tModN, htr]
  rw [hI]
  exact key

/-- **T5, from the parsed `requires` alone** (finding S12). The masked state the program
holds after the approximate modexp (word `eA`) and the ideal masked state (word `eI`) are at
squared distance at most `2δ/W`, `δ = accDelta u`, `W = 2^maskBits`. -/
theorem wordDist_eA_eI_le_of_top (hFL : 2 * u "P" + u "W1" + u "w1" + 14 ≤ FL) :
    wordDist u (eA T u) (eI u) ≤ 2 * (accDelta u : ℝ) / (2 : ℝ) ^ u "maskBits" :=
  wordDist_eA_eI_le FL c T u hu hTab hr hFL (crtUnits_of_top FL c T u hu hTab hr (by omega))

end top

#verify_clean lidx_inj
#verify_clean wordKet_apply
#verify_clean normSq_c0
#verify_clean wordDist_le_of_offsets
#verify_clean mask_fits_of_top
#verify_clean wordDist_eA_eI_le
#verify_clean wordDist_eA_eI_le_of_top

end FormalRV.Audit.Gidney2025.TopFramed
