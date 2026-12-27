import FormalRV.Audit.Gidney2025.Semantic.Composition.TopStages.TopStageL
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3StrictFamily
import FormalRV.Examples.Lookup.RealiserGeneric

/-!
# Cross terms of a positive map sending members to basis projectors

This module shows that a positive, Hermitian-preserving linear map that sends two pure inputs to two
basis projectors sends their cross term onto the two off-diagonal basis entries between them
(`cross_diag`, `cross_line`), so the cross term vanishes once any wire on which the two basis labels
differ is forgotten (`cross_forget`). This is how a caller reads the measured stage `mzDescending` on two
members measuring different words: from its parsed row at each member alone, by positivity, without the
gadget's body.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.SeqBasisWriter (labelOf expand_outerOf)

variable {dim : Nat}

/-- the positive family `Φ((u + t v)(u + t v)†)` written through the cross term -/
theorem cross_psd (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (hpsd : ∀ X : DensityMat dim, X.PosSemidef → (Phi X).PosSemidef)
    (hherm : ∀ X : DensityMat dim, Phi Xᴴ = (Phi X)ᴴ)
    (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (t : ℂ) :
    (Phi (u * uᴴ) + star t • Phi (u * vᴴ) + t • (Phi (u * vᴴ))ᴴ +
      (t * star t) • Phi (v * vᴴ)).PosSemidef := by
  have h := hpsd _ (Matrix.posSemidef_self_mul_conjTranspose (u + t • v))
  have e : (u + t • v) * (u + t • v)ᴴ = u * uᴴ + star t • (u * vᴴ) + t • (v * uᴴ) +
      (t * star t) • (v * vᴴ) := by
    simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    rw [mul_comm (star t) t]
    abel
  have hvu : v * uᴴ = (u * vᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, hvu, map_add, map_add, map_add, map_smul, map_smul, map_smul, hherm] at h
  exact h

theorem psd_diag_re {P : DensityMat dim} (hP : P.PosSemidef) (i : Fin (2 ^ dim)) :
    0 ≤ (P i i).re ∧ (P i i).im = 0 := by
  have h := hP.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact ⟨h.1, h.2.symm⟩

/-- the real part of a diagonal entry along `t = -s x` -/
theorem quad_re (a b x : ℂ) (s : ℝ) (ha : a.im = 0) (hb : b.im = 0) :
    (a + star (-(s : ℂ) * x) * x + (-(s : ℂ) * x) * star x +
      ((-(s : ℂ) * x) * star (-(s : ℂ) * x)) * b).re =
      a.re - 2 * s * Complex.normSq x + s ^ 2 * Complex.normSq x * b.re := by
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, ha, hb]
  ring

section entries
variable (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
  (hpsd : ∀ X : DensityMat dim, X.PosSemidef → (Phi X).PosSemidef)
  (hherm : ∀ X : DensityMat dim, Phi Xᴴ = (Phi X)ᴴ)
  (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
include hpsd hherm

omit hpsd hherm in
theorem cross_entry (t : ℂ) (i j : Fin (2 ^ dim)) :
    (Phi (u * uᴴ) + star t • Phi (u * vᴴ) + t • (Phi (u * vᴴ))ᴴ +
      (t * star t) • Phi (v * vᴴ)) j i =
      Phi (u * uᴴ) j i + star t * Phi (u * vᴴ) j i + t * star (Phi (u * vᴴ) i j) +
        (t * star t) * Phi (v * vᴴ) j i := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]

/-- a nonzero diagonal cross entry needs both diagonal entries -/
theorem cross_diag (i : Fin (2 ^ dim)) (hx : Phi (u * vᴴ) i i ≠ 0) :
    Phi (u * uᴴ) i i ≠ 0 ∧ Phi (v * vᴴ) i i ≠ 0 := by
  set x := Phi (u * vᴴ) i i
  obtain ⟨ha0, ha⟩ := psd_diag_re (hpsd _ (Matrix.posSemidef_self_mul_conjTranspose u)) i
  obtain ⟨hb0, hb⟩ := psd_diag_re (hpsd _ (Matrix.posSemidef_self_mul_conjTranspose v)) i
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  have key (s : ℝ) : 0 ≤ (Phi (u * uᴴ) i i).re - 2 * s * Complex.normSq x +
      s ^ 2 * Complex.normSq x * (Phi (v * vᴴ) i i).re := by
    have h := (psd_diag_re (cross_psd Phi hpsd hherm u v (-(s : ℂ) * x)) i).1
    rw [cross_entry Phi u v, quad_re _ _ _ s ha hb] at h
    exact h
  constructor
  · intro hz
    have hre : (Phi (u * uᴴ) i i).re = 0 := by rw [hz]; rfl
    have k := key (1 / ((Phi (v * vᴴ) i i).re + 1))
    rw [hre] at k
    have hb1 : 0 < (Phi (v * vᴴ) i i).re + 1 := by linarith
    have e : (0 : ℝ) - 2 * (1 / ((Phi (v * vᴴ) i i).re + 1)) * Complex.normSq x +
        (1 / ((Phi (v * vᴴ) i i).re + 1)) ^ 2 * Complex.normSq x * (Phi (v * vᴴ) i i).re =
        -(Complex.normSq x * ((Phi (v * vᴴ) i i).re + 2)) /
          ((Phi (v * vᴴ) i i).re + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at k
    have : 0 < Complex.normSq x * ((Phi (v * vᴴ) i i).re + 2) / ((Phi (v * vᴴ) i i).re + 1) ^ 2 :=
      div_pos (mul_pos hn (by linarith)) (by positivity)
    rw [neg_div] at k
    linarith
  · intro hz
    have hre : (Phi (v * vᴴ) i i).re = 0 := by rw [hz]; rfl
    have k := key (((Phi (u * uᴴ) i i).re + 1) / Complex.normSq x)
    rw [hre, mul_zero, add_zero] at k
    have e : 2 * (((Phi (u * uᴴ) i i).re + 1) / Complex.normSq x) * Complex.normSq x =
        2 * ((Phi (u * uᴴ) i i).re + 1) := by
      field_simp
    linarith

/-- an index with zero diagonal entries in both inputs carries a zero row and column -/
theorem cross_line (i : Fin (2 ^ dim)) (ha : Phi (u * uᴴ) i i = 0)
    (hb : Phi (v * vᴴ) i i = 0) (j : Fin (2 ^ dim)) :
    Phi (u * vᴴ) j i = 0 ∧ Phi (u * vᴴ) i j = 0 := by
  have hA := hpsd _ (Matrix.posSemidef_self_mul_conjTranspose u)
  have hB := hpsd _ (Matrix.posSemidef_self_mul_conjTranspose v)
  have hx : Phi (u * vᴴ) i i = 0 := by
    by_contra hx
    exact (cross_diag Phi hpsd hherm u v i hx).1 ha
  have hcol (t : ℂ) : star t * Phi (u * vᴴ) j i + t * star (Phi (u * vᴴ) i j) = 0 := by
    have hM := cross_psd Phi hpsd hherm u v t
    have hii : (Phi (u * uᴴ) + star t • Phi (u * vᴴ) + t • (Phi (u * vᴴ))ᴴ +
        (t * star t) • Phi (v * vᴴ)) i i = 0 := by
      rw [cross_entry Phi u v, ha, hb, hx]
      simp
    have h := ReadoutGraphSupport.column_zero_of_diag_zero _ hM i hii j
    rw [cross_entry Phi u v,
      ReadoutGraphSupport.column_zero_of_diag_zero _ hA i ha j,
      ReadoutGraphSupport.column_zero_of_diag_zero _ hB i hb j] at h
    simpa using! h
  have h1 := hcol 1
  have h2 := hcol Complex.I
  simp only [star_one, one_mul] at h1
  have hI : Complex.I * (star (Phi (u * vᴴ) i j) - Phi (u * vᴴ) j i) = 0 := by
    rw [← h2, Complex.star_def, Complex.conj_I]
    ring
  have h3 : star (Phi (u * vᴴ) i j) = Phi (u * vᴴ) j i := by
    have := (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.mp this
  have hji : Phi (u * vᴴ) j i = 0 := by
    have : 2 * Phi (u * vᴴ) j i = 0 := by rw [two_mul]; nth_rewrite 2 [← h3]; exact h1
    simpa using! this
  refine ⟨hji, ?_⟩
  rw [hji] at h3
  exact star_eq_zero.mp h3

end entries

/-- the diagonal of a basis projector -/
theorem outerOf_diag (a : Nat → Bool) (i : Fin (2 ^ dim)) :
    outerOf dim a a i i = if i.val = funbool_to_nat dim a then 1 else 0 := by
  unfold outerOf
  rw [Matrix.mul_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    conjTranspose_apply, f_to_vec_apply]
  split_ifs <;> simp

theorem outerOf_idx (a b : Nat → Bool) :
    outerOf dim (labelOf dim (ReadoutGraphSupport.indexOf dim a)) (labelOf dim (ReadoutGraphSupport.indexOf dim b)) = outerOf dim a b := by
  unfold outerOf
  rw [FormalRV.QParamSpec.SeqBasisWriter.f_to_vec_labelOf,
    FormalRV.QParamSpec.SeqBasisWriter.f_to_vec_labelOf]
  rfl

/-- The cross term of two members sent to two basis projectors vanishes once a wire on which
the two projectors differ is forgotten. -/
theorem cross_forget (Phi : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (hpsd : ∀ X : DensityMat dim, X.PosSemidef → (Phi X).PosSemidef)
    (hherm : ∀ X : DensityMat dim, Phi Xᴴ = (Phi X)ᴴ)
    (u v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (a b : Nat → Bool)
    (hA : Phi (u * uᴴ) = outerOf dim a a) (hB : Phi (v * vᴴ) = outerOf dim b b)
    (K : List Nat) (hK : ∀ w ∈ K, w < dim) (w : Nat) (hw : w ∈ K) (hne : a w ≠ b w) :
    forgetRest dim K (Phi (u * vᴴ)) = 0 := by
  have hwd : w < dim := hK w hw
  have hab : (ReadoutGraphSupport.indexOf dim a : Fin (2 ^ dim)) ≠ ReadoutGraphSupport.indexOf dim b := by
    intro h
    have h' : funbool_to_nat dim a = funbool_to_nat dim b := congrArg Fin.val h
    exact hne (FormalRV.Examples.Lookup.RealiserGeneric.funbool_to_nat_inj_below dim a b h' w hwd)
  have hdA (i : Fin (2 ^ dim)) : Phi (u * uᴴ) i i ≠ 0 → i = ReadoutGraphSupport.indexOf dim a := by
    rw [hA, outerOf_diag]
    intro h
    split_ifs at h with hh
    · exact Fin.ext hh
    · exact absurd rfl h
  have hdB (i : Fin (2 ^ dim)) : Phi (v * vᴴ) i i ≠ 0 → i = ReadoutGraphSupport.indexOf dim b := by
    rw [hB, outerOf_diag]
    intro h
    split_ifs at h with hh
    · exact Fin.ext hh
    · exact absurd rfl h
  have hmem (i : Fin (2 ^ dim)) (h : Phi (u * uᴴ) i i ≠ 0 ∨ Phi (v * vᴴ) i i ≠ 0) :
      i = ReadoutGraphSupport.indexOf dim a ∨ i = ReadoutGraphSupport.indexOf dim b := by
    rcases h with h | h
    · exact Or.inl (hdA i h)
    · exact Or.inr (hdB i h)
  have hterm (i j : Fin (2 ^ dim)) :
      forgetRest dim K (Phi (u * vᴴ) i j • outerOf dim (labelOf dim i) (labelOf dim j)) = 0 := by
    by_cases hz : Phi (u * vᴴ) i j = 0
    · rw [hz, zero_smul, FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_zero]
    have hi : Phi (u * uᴴ) i i ≠ 0 ∨ Phi (v * vᴴ) i i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (cross_line Phi hpsd hherm u v i hc.1 hc.2 j).2
    have hj : Phi (u * uᴴ) j j ≠ 0 ∨ Phi (v * vᴴ) j j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (cross_line Phi hpsd hherm u v j hc.1 hc.2 i).1
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨h1, h2⟩ := cross_diag Phi hpsd hherm u v i hz
      exact hab ((hdA i h1).symm.trans (hdB i h2))
    rw [FormalRV.QParamSpec.QParamSpec.Meaning.forgetRest_smul]
    rcases hmem i hi with rfl | rfl <;> rcases hmem j hj with rfl | rfl
    · exact absurd rfl hij
    · rw [outerOf_idx, HoareUnloop3StepCells.forgetRest_outerOf_zero K hK a b w hw hne, smul_zero]
    · rw [outerOf_idx, HoareUnloop3StepCells.forgetRest_outerOf_zero K hK b a w hw
        (fun h ↦ hne h.symm), smul_zero]
    · exact absurd rfl hij
  rw [expand_outerOf dim (Phi (u * vᴴ)), GEWordContract.forgetRest_sum']
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  rw [GEWordContract.forgetRest_sum']
  exact Finset.sum_eq_zero (fun j _ ↦ hterm i j)

#verify_clean cross_forget

end FormalRV.Audit.Gidney2025.TopFramed
