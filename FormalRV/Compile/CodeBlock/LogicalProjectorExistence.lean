import FormalRV.Compile.Code.SignedCodespaceExistence
import FormalRV.Compile.Code.DeclaredLogicalMatrices
import FormalRV.Compile.CodeBlock.LogicalEncoderSearch

/-!
# A nonzero seed for the signed logical encoder

This module derives a nonzero seed for the signed logical encoder from the code declaration. Conjugating by a
declared logical X cancels the unwanted trace term when adding its logical Z (`trace_cancel`,
`x_commutes_projector`), so the joint positive projector has the same nonzero trace as the stabilizer
projector (`joint_trace`, `joint_ne_zero`). `zero_column_exists` concludes that some seed gives a nonzero
zero column.
-/

namespace FormalRV.Compile.LogicalProjectorExistence

open FormalRV.QParamQEC.Syntax CodeInterpretation SignedPauliMatrix EncodingCompleteness
open SignedCodespaceExistence DeclaredLogicalMatrices
open scoped BigOperators

private theorem trace_cancel {P : Type*} [Fintype P] [DecidableEq P]
    (A B C D : Matrix P P ℂ) (hd : D * D = 1)
    (ha : D * A = A * D) (hb : D * B = -(B * D)) (hc : D * C = C * D) :
    Matrix.trace (A * B * C) = 0 := by
  have hm : D * (A * B * C) = -((A * B * C) * D) := by
    calc
      _ = A * (D * B) * C := by simp only [← mul_assoc]; rw [ha]
      _ = -(A * (B * D) * C) := by rw [hb, mul_neg, neg_mul]
      _ = _ := by simp only [mul_assoc]; rw [hc]
  have he : D * (A * B * C) * D = -(A * B * C) := by
    rw [hm, neg_mul, mul_assoc, hd, mul_one]
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm, ← mul_assoc, hd, one_mul, Matrix.trace_neg] at ht
  have hz : (2 : ℂ) * Matrix.trace (A * B * C) = 0 := by linear_combination ht
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

private theorem trace_logicals {P I : Type*} [Fintype P] [DecidableEq P]
    (A : Matrix P P ℂ) (x z : I → Matrix P P ℂ)
    (hx : ∀ i, x i * x i = 1) (ha : ∀ i, x i * A = A * x i)
    (hpair : ∀ i, x i * z i = -(z i * x i))
    (hother : ∀ i j, i ≠ j → x i * z j = z j * x i)
    (is : List I) (hn : is.Nodup) :
    Matrix.trace (A * (is.map (fun i ↦ 1 + z i)).prod) = Matrix.trace A := by
  induction is with
  | nil => simp
  | cons i is ih =>
      have hc : x i * (is.map (fun j ↦ 1 + z j)).prod =
          (is.map (fun j ↦ 1 + z j)).prod * x i := by
        apply Commute.list_prod_right
        intro B hB
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        change x i * (1 + z j) = (1 + z j) * x i
        rw [mul_add, add_mul, mul_one, one_mul,
          hother i j (fun he ↦ (List.nodup_cons.mp hn).1 (he ▸ hj))]
      simp only [List.map_cons, List.prod_cons, add_mul, one_mul, mul_add,
        Matrix.trace_add]
      rw [← mul_assoc, trace_cancel A (z i) _ (x i) (hx i) (ha i) (hpair i) hc,
        add_zero, ih (List.nodup_cons.mp hn).2]

/-- An independent family equipped with Pauli commutation duals has identity projector trace. -/
theorem trace_factors_with_duals {P : Type*} [Fintype P] [DecidableEq P] {r : Nat}
    (s d : Fin r → Matrix P P ℂ) (hd : ∀ i, d i * d i = 1)
    (hpair : ∀ i, d i * s i = -(s i * d i))
    (hother : ∀ i j, i ≠ j → d i * s j = s j * d i) :
    Matrix.trace ((List.finRange r).map (fun i ↦ 1 + s i)).prod = Fintype.card P := by
  simpa using! trace_logicals (1 : Matrix P P ℂ) d s hd (by simp) hpair hother
    (List.finRange r) (List.nodup_finRange _)

theorem projector_append (n : Nat) (as bs : List CodeOper) :
    projectorSum n (as ++ bs) = projectorSum n as * projectorSum n bs := by
  simp only [projector_eq_prod, List.map_append, List.prod_append]

theorem x_commutes_projector (code : CodeBlock) (hc : checkCode code = true)
    (i : Fin code.k) : X code hc i * projectorSum code.n code.stabs =
      projectorSum code.n code.stabs * X code hc i := by
  rw [projector_eq_prod]
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨op, ho, rfl⟩ := List.mem_map.mp hA
  change X code hc i * (1 + signedMatrix code.n (denseOper code.n op)) = _
  rw [mul_add, add_mul, mul_one, one_mul, x_parent code hc i op ho]

theorem joint_trace (code : CodeBlock) (hc : checkCode code = true) :
    Matrix.trace (projectorSum code.n (code.stabs ++ code.logZ)) =
      Matrix.trace (projectorSum code.n code.stabs) := by
  have hlen := (checkCode_basis code hc).2.1
  have hm : (List.finRange code.k).map (fun i ↦ 1 + Z code hc i) =
      code.logZ.map (fun op ↦ 1 + signedMatrix code.n (denseOper code.n op)) := by
    apply List.ext_getElem
    · simpa using! hlen.symm
    · intro j hj hj'
      simp [Z, zWord]
  rw [projector_append, projector_eq_prod code.n code.logZ, ← hm]
  exact trace_logicals _ (X code hc) (Z code hc) (x_involution code hc)
    (x_commutes_projector code hc) (xz_same code hc) (xz_distinct code hc) _
    (List.nodup_finRange _)

/-- The generator's joint projector cannot vanish for a checked, sign-consistent declaration.
No binary-rank, encoder, or candidate-acceptance hypothesis is required for seed existence. -/
theorem joint_ne_zero (code : CodeBlock) (hc : checkCode code = true)
    (hs : CodeRankCertificate.SignedConsistent code) :
    projectorSum code.n (code.stabs ++ code.logZ) ≠ 0 := by
  intro hz
  have ht := joint_trace code hc
  rw [hz, Matrix.trace_zero] at ht
  have hp := projector_trace_positive code hs
  rw [← ht, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

theorem zero_column_exists (code : CodeBlock) (hc : checkCode code = true)
    (hs : CodeRankCertificate.SignedConsistent code) :
    ∃ seed, FastEncodingCompleteness.values (LogicalEncoderSearch.zeroColumn code seed) ≠ 0 := by
  classical
  by_contra h
  apply joint_ne_zero code hc hs
  have hz : exactProjectorSum code.n (code.stabs ++ code.logZ) = 0 := by
    funext i j
    have hj := not_not.mp (not_exists.mp h j)
    rw [LogicalEncoderSearch.zeroColumn, FastEncodingCompleteness.values_projector,
      Matrix.mulVec_single_one] at hj
    exact congrFun hj i
  rw [← exactProjectorSum_correct, hz, map_zero]

#verify_clean projector_append
#verify_clean trace_factors_with_duals
#verify_clean x_commutes_projector
#verify_clean joint_trace
#verify_clean joint_ne_zero
#verify_clean zero_column_exists

end FormalRV.Compile.LogicalProjectorExistence
