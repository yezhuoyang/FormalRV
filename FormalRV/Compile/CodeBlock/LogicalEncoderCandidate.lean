import FormalRV.Compile.CodeBlock.LogicalProjectorExistence
import Mathlib.Data.List.Enum

/-!
# Declaration-derived obligations for sparse signed encoder candidates

This module proves declaration-derived obligations for the actual sparse signed encoder candidates:
`positive_candidate_exists` (a seed with positive norm exists), `candidate_entry`, and
`candidate_stabilizers` (every candidate column is fixed by the stabilizers, from `zero_parent_fixed`,
`fold_fixed` and `column_parent_fixed`). These proofs target the existing certifier equations and do not
assume an accepted candidate.
-/

namespace FormalRV.Compile.LogicalEncoderCandidate

open FormalRV.QParamQEC.Syntax CodeInterpretation SignedPauliMatrix ExactCodeEncoder
open EncodingCompleteness FastEncodingCompleteness LogicalEncoderSearch
open SignedCodespaceExistence LogicalProjectorExistence DeclaredLogicalMatrices
open scoped BigOperators Matrix

theorem norm_positive (code : CodeBlock) (seed : Fin (2 ^ code.n))
    (hs : values (zeroColumn code seed) ≠ 0) : 0 < (candidate code seed).normSquared := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, values (zeroColumn code seed) i ≠ 0 := by
    by_contra h
    apply hs
    funext i
    exact not_not.mp (not_exists.mp h i)
  let v := values (zeroColumn code seed)
  have hpos : 0 < (v i).re * (v i).re + (v i).im * (v i).im := by
    by_contra h
    have hr : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    apply hi
    exact Zsqrtd.ext hr him
  change 0 < (∑ j : Fin (2 ^ code.n), ((v j).re * (v j).re + (v j).im * (v j).im)).toNat
  have hsum : 0 < ∑ j : Fin (2 ^ code.n), ((v j).re * (v j).re + (v j).im * (v j).im) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun j ↦ (v j).re * (v j).re + (v j).im * (v j).im) (fun j _ ↦ by
      nlinarith [sq_nonneg (v j).re, sq_nonneg (v j).im]) (Finset.mem_univ i))
  omega

theorem positive_candidate_exists (code : CodeBlock) (hc : checkCode code = true)
    (hs : CodeRankCertificate.SignedConsistent code) :
    ∃ seed, 0 < (candidate code seed).normSquared := by
  obtain ⟨seed, hv⟩ := zero_column_exists code hc hs
  exact ⟨seed, norm_positive code seed hv⟩

theorem zero_parent_fixed (code : CodeBlock) (hc : checkCode code = true)
    (op : CodeOper) (ho : op ∈ code.stabs) (seed : Fin (2 ^ code.n)) :
    exactSigned code.n (denseOper code.n op) *ᵥ values (zeroColumn code seed) =
      values (zeroColumn code seed) := by
  have hm : exactSigned code.n (denseOper code.n op) *
      exactProjectorSum code.n (code.stabs ++ code.logZ) =
        exactProjectorSum code.n (code.stabs ++ code.logZ) := by
    apply Matrix.map_injective GaussianInt.toComplex_injective
    dsimp only
    have hp : (exactProjectorSum code.n (code.stabs ++ code.logZ)).map GaussianInt.toComplex =
        projectorSum code.n (code.stabs ++ code.logZ) := exactProjectorSum_correct _ _
    rw [Matrix.map_mul, exactSigned_correct, hp,
      projector_append, ← mul_assoc, checked_projector_fixed code hc op ho]
  rw [zeroColumn, values_projector, Matrix.mulVec_mulVec, hm]

private theorem fold_fixed (n : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) GaussianInt)
    (xs : List (CodeOper × Nat)) (bits : Nat)
    (hc : ∀ e ∈ xs, A * exactSigned n (denseOper n e.1) = exactSigned n (denseOper n e.1) * A)
    (v : Sparse (Fin (2 ^ n))) (hv : A *ᵥ values v = values v) :
    A *ᵥ values (xs.foldl (fun previous entry ↦
      if bits.testBit entry.2 then action n (denseOper n entry.1) previous
      else previous) v) = values (xs.foldl (fun previous entry ↦
        if bits.testBit entry.2 then action n (denseOper n entry.1) previous else previous) v) := by
  induction xs generalizing v with
  | nil => exact hv
  | cons e xs ih =>
      simp only [List.foldl_cons]
      apply ih (fun f hf ↦ hc f (by simp [hf]))
      split
      · rw [values_action, Matrix.mulVec_mulVec, hc e (by simp),
          ← Matrix.mulVec_mulVec, hv]
      · exact hv

theorem column_parent_fixed (code : CodeBlock) (hc : checkCode code = true)
    (op : CodeOper) (ho : op ∈ code.stabs) (seed : Fin (2 ^ code.n)) (j : Fin (2 ^ code.k)) :
    exactSigned code.n (denseOper code.n op) *ᵥ values (column code seed j) =
      values (column code seed j) := by
  apply fold_fixed code.n _ code.logX.zipIdx j.val _ _ (zero_parent_fixed code hc op ho seed)
  refine (List.forall_mem_zipIdx' (l := code.logX) (p := fun e ↦
    exactSigned code.n (denseOper code.n op) * exactSigned code.n (denseOper code.n e.1) =
      exactSigned code.n (denseOper code.n e.1) * exactSigned code.n (denseOper code.n op))).mpr ?_
  intro i hi
  have hik : i < code.k := by have := (checkCode_basis code hc).1; omega
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, exactSigned_correct, exactSigned_correct]
  exact (x_parent code hc ⟨i, hik⟩ op ho).symm

theorem candidate_entry (code : CodeBlock) (seed : Fin (2 ^ code.n))
    (i : Fin (2 ^ code.n)) (j : Fin (2 ^ code.k)) :
    (candidate code seed).amplitudes i j = values (column code seed j) i := by
  simp [candidate, Vector.get]
  rfl

/-- Every candidate, including a zero seed, satisfies the actual signed stabilizer check. -/
theorem candidate_stabilizers (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) :
    code.stabs.all (fun op ↦ decide (exactSigned code.n (denseOper code.n op) *
      (candidate code seed).amplitudes = (candidate code seed).amplitudes)) = true := by
  apply List.all_eq_true.mpr
  intro op ho
  apply decide_eq_true
  funext i j
  simpa only [Matrix.mul_apply, candidate_entry] using!
    congrFun (column_parent_fixed code hc op ho seed j) i

#verify_clean norm_positive
#verify_clean positive_candidate_exists
#verify_clean zero_parent_fixed
#verify_clean column_parent_fixed
#verify_clean candidate_entry
#verify_clean candidate_stabilizers

end FormalRV.Compile.LogicalEncoderCandidate
