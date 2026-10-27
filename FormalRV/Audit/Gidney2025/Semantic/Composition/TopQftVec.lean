import FormalRV.Audit.Gidney2025.Semantic.Composition.TopFrame
import FormalRV.Audit.Gidney2025.Semantic.Composition.TopOrtho
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftFramedRow

/-!
# Readout row's family columns at one label in the gradient frame

This module evaluates the framed `gQftMeasure` row's two family columns at one basis label in the
gradient frame. A label with a clear gradient band and clear records (`QAdm`), dressed with the gradient
state, is the row's `assumes` column at the table `αf` (`in_f`, by the column orthogonality of the parsed
readout phase), and at that table the `ensures` column of reading `r` is the label with the data word
reversed and the records written (`qπ`), dressed alike, times the readout phase `qφ` (`out_f`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareQftMeasureState (Inst Geo lab P ω rail0 rail1 rail2)
open HoareQftMeasureSteps (amp nrm)
open QftMeasureFramed (Qr SS camp pamp clab labZ sum_SS Qr_g Qr_w Qr_base Qr_cb Qr_gradBase Qr_dim)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_at bandOverW_off)

/-- the data word a label holds -/
def xw (Q : Inst) (f : Nat → Bool) : Nat := bitWord (fun j ↦ f (Q.base + j)) Q.w

/-- a label the readout admits: the gradient band and every record clear -/
def QAdm (Q : Inst) (f : Nat → Bool) : Prop :=
  (∀ j, j < 3 * Q.g → f (Q.gradBase + j) = false) ∧
    (∀ j, j < Q.w + (Q.w - 1) * (Q.g - 1) → f (Q.cb + j) = false)

/-- the readout phase of reading `r` on a label -/
noncomputable def qφ (Q : Inst) (r : Nat) (f : Nat → Bool) : ℂ :=
  ω Q (P (Qr Q r) 0 (xw Q f) : ℤ) / (Real.sqrt ((2 : ℝ) ^ Q.w) : ℂ)

/-- the label after reading `r`: the data word reversed, the records written -/
def qπ (Q : Inst) (r : Nat) (f : Nat → Bool) : Nat → Bool :=
  labZ (Qr Q r) (bitWord f Q.dim) Q.w Q.w 0 0

/-- the amplitude table of one label -/
noncomputable def αf (Q : Inst) (f : Nat → Bool) : Nat → ℂ := fun n ↦
  if n % 2 ^ Q.dim = bitWord f Q.dim then qφ Q (n / 2 ^ Q.dim) f else 0

/-- the `assumes` column -/
noncomputable def inV (Q : Inst) (α : Nat → ℂ) : Matrix (Fin (2 ^ Q.dim)) (Fin 1) ℂ :=
  ∑ i ∈ SS Q 0, pamp Q α 0 0 i • f_to_vec Q.dim (clab Q 0 0 i)

/-- the `ensures` column of reading `r` -/
noncomputable def outV (Q : Inst) (r : Nat) (α : Nat → ℂ) : Matrix (Fin (2 ^ Q.dim)) (Fin 1) ℂ :=
  ∑ i ∈ SS Q Q.w, camp Q α Q.w r i • f_to_vec Q.dim (clab Q Q.w r i)

section labels
variable (Q : Inst) (G : Geo Q)
include G

theorem wire0_eq (i : Nat) : ScatterBandFramed.wire Q.gradBase i = rail1 Q i := by
  unfold ScatterBandFramed.wire rail1; omega

omit G in
theorem band_fit (i : Nat) (hi : i < Q.g) (hd : Q.gradBase + 3 * Q.g ≤ Q.dim) :
    Q.gradBase + 1 + 3 * i < Q.dim := by omega

/-- a label is its gradient-clear canonical label with the gradient written in -/
theorem labZ_k (R : Inst) (hR : R.g = Q.g ∧ R.gradBase = Q.gradBase) (z sd sr x k q : Nat) :
    bandOverW (labZ R z sd sr x 0) (ScatterBandFramed.wire Q.gradBase) Q.g k q = labZ R z sd sr x k q := by
  have hinj : ∀ a b, a < Q.g → b < Q.g →
      ScatterBandFramed.wire Q.gradBase a = ScatterBandFramed.wire Q.gradBase b → a = b := by
    intro a b _ _ h; unfold ScatterBandFramed.wire at h; omega
  by_cases hq : ∃ j, j < Q.g ∧ q = ScatterBandFramed.wire Q.gradBase j
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [bandOverW_at _ _ _ Q.g j hj hinj]
    have hn : QftMeasureFramed.Named R (ScatterBandFramed.wire Q.gradBase j) := by
      left; unfold ScatterBandFramed.wire; rw [hR.1, hR.2]; omega
    rw [QftMeasureFramed.labZ_named _ _ _ _ _ _ _ hn,
      show ScatterBandFramed.wire Q.gradBase j = rail1 R j by
        unfold ScatterBandFramed.wire rail1; rw [hR.2]; omega,
      HoareQftMeasureState.lab_rail1 R _ _ _ _ j (by rw [hR.1]; exact hj)]
  · push Not at hq
    rw [bandOverW_off _ _ _ Q.g q (fun i hi h ↦ hq i hi h)]
    unfold labZ
    rw [HoareLoop1Coherent.writeAll_apply, HoareLoop1Coherent.writeAll_apply]
    split_ifs
    · rfl
    · apply HoareQftMeasureState.lab_congr_k
      intro j hj he
      apply hq j (by rw [← hR.1]; exact hj)
      rw [he]; unfold ScatterBandFramed.wire rail1; rw [hR.2]; omega

/-- an admitted label is its canonical input label -/
theorem labZ_adm (f : Nat → Bool) (hf : QAdm Q f) (q : Nat) (hq : q < Q.dim) :
    labZ (Qr Q 0) (bitWord f Q.dim) 0 0 (xw Q f) 0 q = f q := by
  have G0 := QftMeasureFramed.geo_r Q G 0 (Nat.two_pow_pos _)
  have := G.grad_sep; have := G.base_cb
  rcases HoareQftMeasureState.classify (Qr Q 0) G0 q with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ho
  · rw [QftMeasureFramed.labZ_named _ _ _ _ _ _ _
      (by left; simp only [rail0, Qr_gradBase, Qr_g] at hj ⊢; omega),
      HoareQftMeasureState.lab_rail0 _ G0 _ _ _ _ j hj]
    have := hf.1 (3 * j) (by simp at hj; omega)
    unfold rail0; simpa using this.symm
  · rw [QftMeasureFramed.labZ_named _ _ _ _ _ _ _
      (by left; simp only [rail1, Qr_gradBase, Qr_g] at hj ⊢; omega),
      HoareQftMeasureState.lab_rail1 _ _ _ _ _ j hj, Nat.zero_testBit]
    have := hf.1 (3 * j + 1) (by simp at hj; omega)
    unfold rail1; simp only [Qr_gradBase]; rw [← Nat.add_assoc] at this; exact this.symm
  · rw [QftMeasureFramed.labZ_named _ _ _ _ _ _ _
      (by left; simp only [rail2, Qr_gradBase, Qr_g] at hj ⊢; omega),
      HoareQftMeasureState.lab_rail2 _ G0 _ _ _ _ j hj]
    have := hf.1 (3 * j + 2) (by simp at hj; omega)
    unfold rail2; simp only [Qr_gradBase]; rw [← Nat.add_assoc] at this; exact this.symm
  · simp only [Qr_base, Qr_w] at hj ⊢
    rw [QftMeasureFramed.labZ_named _ _ _ _ _ _ _ (by right; left; simp; omega),
      show Q.base + j = (Qr Q 0).base + j from rfl,
      HoareQftMeasureState.lab_data_lo _ G0 _ _ _ _ j (by simp; omega), xw,
      testBit_bitWord _ _ _ hj]
    rfl
  · simp only [Qr_cb, Qr_w, Qr_g] at hj ⊢
    rw [QftMeasureFramed.labZ_named _ _ _ _ _ _ _ (by right; right; simp; omega),
      HoareQftMeasureState.lab_zero _ _ _ _ _ _ (fun t ht ↦ by simp at ht ⊢; omega)
        (fun t ht ↦ by simp at ht ⊢; omega) (fun t ht ↦ absurd ht (Nat.not_lt_zero _)),
      hf.2 j hj]
  · rw [QftMeasureFramed.labZ_spect _ _ _ _ _ _ _ (by simpa using hq)
      (QftMeasureFramed.not_named Q q ho 0), testBit_bitWord _ _ _ hq]

end labels

/-! ### The two columns at one label -/

theorem inV_expand (Q : Inst) (G : Geo Q) (α : Nat → ℂ) :
    inV Q α = ∑ z ∈ Finset.range (2 ^ Q.dim), ∑ s ∈ Finset.range (2 ^ Q.w),
      ∑ x ∈ Finset.range (2 ^ Q.w), ∑ k ∈ Finset.range (2 ^ Q.g),
        (α (z + 2 ^ Q.dim * s) * amp (Qr Q s) 0 x k) •
          f_to_vec Q.dim (labZ (Qr Q 0) z 0 0 x k) := by
  unfold inV
  rw [sum_SS]
  simp only [Nat.sub_zero, QftMeasureFramed.pamp_zero Q G]
  rfl

theorem αf_at (Q : Inst) (f : Nat → Bool) (z s : Nat) (hz : z < 2 ^ Q.dim) :
    αf Q f (z + 2 ^ Q.dim * s) = if z = bitWord f Q.dim then qφ Q s f else 0 := by
  unfold αf
  have h1 : (z + 2 ^ Q.dim * s) % 2 ^ Q.dim = z := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  have h2 : (z + 2 ^ Q.dim * s) / 2 ^ Q.dim = s := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hz, zero_add]
  rw [h1, h2]

theorem sqrt_two_pow_sq (n : Nat) :
    (Real.sqrt ((2 : ℝ) ^ n) : ℂ) * (Real.sqrt ((2 : ℝ) ^ n) : ℂ) = (2 : ℂ) ^ n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; ring

theorem sqrt_two_pow_ne (n : Nat) : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  exact_mod_cast this.ne'

/-- the phase and the gradient phase -/
theorem ω_gph (Q : Inst) (k : Nat) : ω Q (-(k : ℤ)) = GradientPrepFramed.gph Q.g k := by
  unfold ω GradientPrepFramed.gph
  push_cast
  ring_nf

/-- the coefficient of one input member at the label's table -/
theorem in_coef (Q : Inst) (hg : 1 ≤ Q.g) (f : Nat → Bool) (x k : Nat) (hx : x < 2 ^ Q.w) :
    ∑ s ∈ Finset.range (2 ^ Q.w), qφ Q s f * amp (Qr Q s) 0 x k =
      if xw Q f = x then GradientPrepFramed.gph Q.g k / (Real.sqrt ((2 : ℝ) ^ Q.g) : ℂ)
      else 0 := by
  have hs (s : Nat) : qφ Q s f * amp (Qr Q s) 0 x k =
      (ω Q ((P (Qr Q s) 0 (xw Q f) : ℤ) - (P (Qr Q s) 0 x : ℤ)) *
        (ω Q (-(k : ℤ)) / ((Real.sqrt ((2 : ℝ) ^ Q.w) : ℂ) *
          ((Real.sqrt ((2 : ℝ) ^ Q.w) : ℂ) * (Real.sqrt ((2 : ℝ) ^ Q.g) : ℂ))))) := by
    unfold qφ amp nrm
    rw [show (-(P (Qr Q s) 0 x : ℤ) - k) = (-(P (Qr Q s) 0 x : ℤ)) + -(k : ℤ) by ring,
      HoareQftMeasureState.ω_add,
      show ((P (Qr Q s) 0 (xw Q f) : ℤ) - (P (Qr Q s) 0 x : ℤ)) =
        (P (Qr Q s) 0 (xw Q f) : ℤ) + -(P (Qr Q s) 0 x : ℤ) by ring,
      HoareQftMeasureState.ω_add]
    simp only [Qr_w, Qr_g, Nat.sub_zero]
    have := sqrt_two_pow_ne Q.w
    have := sqrt_two_pow_ne Q.g
    field_simp
    rfl
  rw [Finset.sum_congr rfl (fun s _ ↦ hs s), ← Finset.sum_mul]
  have hc := col_ortho Q hg (xw Q f) x (bitWord_lt _ _) hx
  simp only [QftMeasureFramed.Qr] at hc ⊢
  rw [hc]
  split_ifs
  · rw [ω_gph]
    have h1 := sqrt_two_pow_sq Q.w
    have := sqrt_two_pow_ne Q.w
    have := sqrt_two_pow_ne Q.g
    field_simp
    rw [← h1]
    ring
  · rw [zero_mul]

/-- an admitted label dressed with the gradient state is the `assumes` column at its table -/
theorem in_f (Q : Inst) (G : Geo Q) (f : Nat → Bool) (hf : QAdm Q f) :
    inV Q (αf Q f) = gU Q.dim Q.gradBase Q.g * f_to_vec Q.dim f := by
  have hg1 : 1 ≤ Q.g := by have := G.g2; omega
  have hd : Q.gradBase + 3 * Q.g ≤ Q.dim := by
    have := G.grad_sep; have := G.base_cb; have := G.cb_dim; omega
  have hband : ∀ i, i < Q.g → f (Q.gradBase + 1 + 3 * i) = false := by
    intro i hi
    have := hf.1 (3 * i + 1) (by omega)
    rw [show Q.gradBase + 1 + 3 * i = Q.gradBase + (3 * i + 1) by ring]; exact this
  rw [gU_vec Q.dim Q.gradBase Q.g (fun i hi ↦ band_fit Q i hi hd) f hband, inV_expand Q G]
  have hzf : bitWord f Q.dim < 2 ^ Q.dim := bitWord_lt _ _
  rw [Finset.sum_eq_single_of_mem (bitWord f Q.dim) (Finset.mem_range.mpr hzf) (fun z hz hne ↦
    Finset.sum_eq_zero (fun s _ ↦ Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun k _ ↦ by
      rw [αf_at Q f z s (Finset.mem_range.mp hz), if_neg hne, zero_mul, zero_smul]))))]
  simp only [αf_at Q f _ _ hzf, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := Finset.range (2 ^ Q.w)) (t := Finset.range (2 ^ Q.g))]
  rw [Finset.sum_comm]
  have hxf : xw Q f < 2 ^ Q.w := bitWord_lt _ _
  rw [Finset.sum_eq_single_of_mem (xw Q f) (Finset.mem_range.mpr hxf) (fun x hx hne ↦
    Finset.sum_eq_zero (fun k _ ↦ by
      rw [← Finset.sum_smul, in_coef Q hg1 f x k (Finset.mem_range.mp hx),
        if_neg (Ne.symm hne), zero_smul]))]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [← Finset.sum_smul, in_coef Q hg1 f _ k hxf, if_pos rfl]
  congr 1
  apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
  intro q hq
  rw [← labZ_k Q G (Qr Q 0) ⟨rfl, rfl⟩]
  by_cases hb : ∃ j, j < Q.g ∧ q = ScatterBandFramed.wire Q.gradBase j
  · obtain ⟨j, hj, rfl⟩ := hb
    have hinj : ∀ a b, a < Q.g → b < Q.g →
        ScatterBandFramed.wire Q.gradBase a = ScatterBandFramed.wire Q.gradBase b → a = b := by
      intro a b _ _ h; unfold ScatterBandFramed.wire at h; omega
    rw [bandOverW_at _ _ _ Q.g j hj hinj, bandOverW_at _ _ _ Q.g j hj hinj]
  · push Not at hb
    rw [bandOverW_off _ _ _ Q.g q (fun i hi h ↦ hb i hi h),
      bandOverW_off _ _ _ Q.g q (fun i hi h ↦ hb i hi h), labZ_adm Q G f hf q hq]

/-- at a label's table the `ensures` column of reading `r` is the read label, dressed -/
theorem out_f (Q : Inst) (G : Geo Q) (f : Nat → Bool) (r : Nat)
    (hr : r < 2 ^ Q.w) :
    outV Q r (αf Q f) = qφ Q r f • (gU Q.dim Q.gradBase Q.g * f_to_vec Q.dim (qπ Q r f)) := by
  have hd : Q.gradBase + 3 * Q.g ≤ Q.dim := by
    have := G.grad_sep; have := G.base_cb; have := G.cb_dim; omega
  have Gr := QftMeasureFramed.geo_r Q G r hr
  have hband : ∀ i, i < Q.g → qπ Q r f (Q.gradBase + 1 + 3 * i) = false := by
    intro i hi
    unfold qπ
    rw [show Q.gradBase + 1 + 3 * i = rail1 (Qr Q r) i by unfold rail1; simp only [Qr_gradBase]; ring,
      QftMeasureFramed.labZ_named _ _ _ _ _ _ _
        (by left; unfold rail1; simp only [Qr_gradBase, Qr_g]; omega),
      HoareQftMeasureState.lab_rail1 _ _ _ _ _ i (by simpa using hi), Nat.zero_testBit]
  rw [gU_vec Q.dim Q.gradBase Q.g (fun i hi ↦ band_fit Q i hi hd) _ hband, Finset.smul_sum]
  unfold outV
  rw [sum_SS]
  have hzf : bitWord f Q.dim < 2 ^ Q.dim := bitWord_lt _ _
  rw [Finset.sum_eq_single_of_mem (bitWord f Q.dim) (Finset.mem_range.mpr hzf) (fun z hz hne ↦
    Finset.sum_eq_zero (fun s _ ↦ Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun k _ ↦ by
      unfold camp
      split_ifs
      · rw [αf_at Q f z s (Finset.mem_range.mp hz), if_neg hne, zero_mul, zero_smul]
      · rw [zero_smul]))))]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr) (fun s hs hne ↦
    Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun k _ ↦ by
      unfold camp
      rw [if_neg (by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]; exact hne), zero_smul])))]
  rw [Nat.sub_self, pow_zero, Finset.sum_range_one]
  have hamp (k : Nat) : amp (Qr Q r) Q.w 0 k =
      GradientPrepFramed.gph Q.g k / (Real.sqrt ((2 : ℝ) ^ Q.g) : ℂ) := by
    unfold amp nrm
    rw [HoareQftMeasureState.P_top _ _ (by simp) 0]
    simp only [Qr_w, Qr_g, Nat.sub_self, pow_zero, Nat.cast_zero, neg_zero, zero_sub,
      Real.sqrt_one, Complex.ofReal_one, one_mul]
    rw [ω_gph, mul_one_div]
    rfl
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  unfold camp
  rw [if_pos (Nat.mod_eq_of_lt hr), αf_at Q f _ _ hzf, if_pos rfl, hamp k, smul_smul]
  congr 1
  apply FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below
  intro q _
  unfold qπ QftMeasureFramed.clab
  exact (labZ_k Q G (Qr Q r) ⟨rfl, rfl⟩ _ _ _ _ k q).symm

#verify_clean in_f
#verify_clean out_f

end FormalRV.Audit.Gidney2025.TopFramed
