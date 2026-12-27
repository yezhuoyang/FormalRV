import FormalRV.Compile.CodeBlock.LogicalEncoderOrbit

/-!
# Orthogonality and normalization of the signed logical encoder

This module proves orthogonality and exact normalization of the generated signed logical encoder. Distinct
computational labels have different declared logical-Z eigenvalues (`column_eigen`, `differing_bit`), so
the columns are orthogonal (`eigen_orthogonal`, `columns_orthogonal`); `candidate_gram` gives the Gram
matrix, and `encoder_check_exists` shows some seed passes the exact encoder check.
-/

namespace FormalRV.Compile.LogicalEncoderGram

open FormalRV.QParamQEC.Syntax CodeInterpretation SignedPauliMatrix ExactCodeEncoder
open EncodingCompleteness FastEncodingCompleteness LogicalEncoderSearch
open SignedCodespaceExistence LogicalProjectorExistence DeclaredLogicalMatrices
open LogicalEncoderCandidate LogicalEncoderOrbit
open scoped BigOperators Matrix

theorem zero_z_fixed (code : CodeBlock) (hc : checkCode code = true)
    (i : Fin code.k) (seed : Fin (2 ^ code.n)) :
    zExact code hc i *ᵥ values (zeroColumn code seed) = values (zeroColumn code seed) := by
  have hm : zExact code hc i * exactProjectorSum code.n (code.stabs ++ code.logZ) =
      exactProjectorSum code.n (code.stabs ++ code.logZ) := by
    apply Matrix.map_injective GaussianInt.toComplex_injective
    dsimp only
    have hp : (exactProjectorSum code.n (code.stabs ++ code.logZ)).map GaussianInt.toComplex =
        projectorSum code.n (code.stabs ++ code.logZ) := exactProjectorSum_correct _ _
    rw [Matrix.map_mul, zExact, exactSigned_correct, hp]
    apply projector_left_fixed code.n _ (Z code hc i) (z_involution code hc i)
    · refine ⟨_, List.mem_append_right _ (List.getElem_mem
        (by have := (checkCode_basis code hc).2.1; omega)), rfl⟩
    · intro op hop
      rcases List.mem_append.mp hop with hp | hz
      · exact z_parent code hc i op hp
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
        have hjk : j < code.k := by have := (checkCode_basis code hc).2.1; omega
        exact zz_commutes code hc i ⟨j, hjk⟩
  rw [zeroColumn, values_projector, Matrix.mulVec_mulVec, hm]

theorem column_eigen (code : CodeBlock) (hc : checkCode code = true)
    (i : Fin code.k) (seed : Fin (2 ^ code.n)) (j : Fin (2 ^ code.k)) :
    zExact code hc i *ᵥ values (column code seed j) =
      (if j.val.testBit i.val then (-1 : GI) else 1) • values (column code seed j) := by
  classical
  rw [column_run code hc]
  have he := run_eigen (zExact code hc i) (xExact code hc) (fun l ↦ j.val.testBit l.val)
    (fun l ↦ if i = l then (-1 : GI) else 1) (zx_sign code hc i)
    (List.finRange code.k) (values (zeroColumn code seed)) 1
    (by simpa using! zero_z_fixed code hc i seed)
  have hf : (fun l : Fin code.k ↦
      if j.val.testBit l.val then (if i = l then (-1 : GI) else 1) else 1) =
        (fun l ↦ if i = l then (if j.val.testBit i.val then (-1 : GI) else 1) else 1) := by
    funext l
    by_cases hi : i = l
    · subst l
      simp
    · simp [hi]
  rw [hf, selected_sign _ _ _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange i), mul_one] at he
  exact he

private theorem differing_bit {k : Nat} (a b : Fin (2 ^ k)) (hab : a ≠ b) :
    ∃ i : Fin k, a.val.testBit i.val ≠ b.val.testBit i.val := by
  classical
  by_contra h
  apply hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact not_not.mp (not_exists.mp h ⟨i, hi⟩)
  · have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hp)]

private theorem eigen_orthogonal {P : Type*} [Fintype P]
    (A : Matrix P P GI) (ha : A.conjTranspose = A) (u v : P → GI)
    (b c : Bool) (hbc : b ≠ c)
    (hu : A *ᵥ u = (if b then (-1 : GI) else 1) • u)
    (hv : A *ᵥ v = (if c then (-1 : GI) else 1) • v) : inner u v = 0 := by
  have he : inner (A *ᵥ u) v = inner u (A *ᵥ v) := by
    simp only [LogicalEncoderOrbit.inner, Matrix.star_mulVec, ha, Matrix.dotProduct_mulVec]
  rw [hu, hv] at he
  have hz : (2 : GI) * inner u v = 0 := by
    cases b <;> cases c
    · exact (hbc rfl).elim
    · simp [LogicalEncoderOrbit.inner] at he
      change (2 : GI) * (star u ⬝ᵥ v) = 0
      linear_combination he
    · simp [LogicalEncoderOrbit.inner] at he
      change (2 : GI) * (star u ⬝ᵥ v) = 0
      linear_combination -he
    · exact (hbc rfl).elim
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

theorem columns_orthogonal (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) (a b : Fin (2 ^ code.k)) (hab : a ≠ b) :
    inner (values (column code seed a)) (values (column code seed b)) = 0 := by
  obtain ⟨i, hi⟩ := differing_bit a b hab
  exact eigen_orthogonal (zExact code hc i) (z_hermitian code hc i) _ _ _ _ hi
    (column_eigen code hc i seed a) (column_eigen code hc i seed b)

theorem inner_self {P : Type*} [Fintype P] (v : P → GI) :
    inner v v = ((∑ i, ((v i).re * (v i).re + (v i).im * (v i).im) : ℤ) : GI) := by
  simp only [LogicalEncoderOrbit.inner, dotProduct, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Zsqrtd.ext <;> simp
  ring

theorem zero_inner_norm (code : CodeBlock) (seed : Fin (2 ^ code.n)) :
    inner (values (zeroColumn code seed)) (values (zeroColumn code seed)) =
      ((candidate code seed).normSquared : GI) := by
  rw [inner_self]
  let v := values (zeroColumn code seed)
  have hn : 0 ≤ ∑ i : Fin (2 ^ code.n), ((v i).re * (v i).re + (v i).im * (v i).im) :=
    Finset.sum_nonneg (fun i _ ↦ by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im])
  change ((∑ i, ((v i).re * (v i).re + (v i).im * (v i).im) : ℤ) : GI) =
    (((∑ i, ((v i).re * (v i).re + (v i).im * (v i).im) : ℤ).toNat : Nat) : GI)
  have he : ((∑ i, ((v i).re * (v i).re + (v i).im * (v i).im) : ℤ).toNat : ℤ) =
      ∑ i, ((v i).re * (v i).re + (v i).im * (v i).im) := by omega
  exact (congrArg (Int.cast : ℤ → GI) he).symm

/-- The full exact Gram equation, including every off-diagonal entry and the computed norm. -/
theorem candidate_gram (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) :
    (candidate code seed).amplitudes.conjTranspose * (candidate code seed).amplitudes =
      ((candidate code seed).normSquared : GI) • 1 := by
  funext a b
  have he : ((candidate code seed).amplitudes.conjTranspose *
      (candidate code seed).amplitudes) a b =
        inner (values (column code seed a)) (values (column code seed b)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, candidate_entry,
      LogicalEncoderOrbit.inner, dotProduct, Pi.star_apply]
  rw [he]
  by_cases hab : a = b
  · subst b
    rw [column_inner code hc, zero_inner_norm]
    simp
  · rw [columns_orthogonal code hc seed a b hab]
    simp [hab]

theorem encoder_check_exists (code : CodeBlock) (hc : checkCode code = true)
    (hs : CodeRankCertificate.SignedConsistent code) :
    ∃ seed, ExactMatrixEncoder.check (candidate code seed) = true := by
  obtain ⟨seed, hp⟩ := positive_candidate_exists code hc hs
  exact ⟨seed, by simp [ExactMatrixEncoder.check, hp, candidate_gram code hc seed]⟩

#verify_clean zero_z_fixed
#verify_clean column_eigen
#verify_clean columns_orthogonal
#verify_clean inner_self
#verify_clean zero_inner_norm
#verify_clean candidate_gram
#verify_clean encoder_check_exists

end FormalRV.Compile.LogicalEncoderGram
