import FormalRV.QParamSpec.Hoare.Measure.MeasuringRow

/-!
# Record partitions for conditional assertions

This module defines the record partition used by conditional assertions: `projector` (the shared
`bandProj`), `branch` and `ClassicalOn`, with all channel composition through `c_eval`. It proves
the projector algebra (`projector_hermitian`, `projector_idempotent`, `projector_sum`,
`projector_orthogonal`), the branch algebra (`branch_branch`, `sum_branches_classical`,
`eq_of_classical_branches`, `channel_of_branches`) and the Born weights of branches. A classical
mixture has an explicit reconstruction equation; `diagonal_branches_are_insufficient` shows that
equal diagonal branches alone do not imply it.

This module supplies algebra only. It does not add a source clause or discharge a parsed row.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPartition

open scoped BigOperators Classical ComplexOrder
open Matrix FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_finset_sum)
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandProj bandReadsProb)
open FormalRV.QParamSpec.BasisRail (strideWires bitWord_lt)

/-- A bounded reading uses exactly the existing contiguous-band projector. -/
noncomputable def projector (dim base width : Nat) (m : Fin (2 ^ width)) : Square dim :=
  bandProj dim (strideWires base 1 width) (Nat.testBit m.val)

/-- A branch is subnormalized: its trace is its Born weight. -/
noncomputable def branch (dim base width : Nat) (m : Fin (2 ^ width))
    (rho : DensityMat dim) : DensityMat dim :=
  projector dim base width m * rho * (projector dim base width m)ᴴ

/-- Classical records require equality with the sum of their diagonal branches. -/
noncomputable def ClassicalOn (dim base width : Nat) (rho : DensityMat dim) : Prop :=
  rho = ∑ m, branch dim base width m rho

theorem projector_hermitian (dim base width : Nat) (m : Fin (2 ^ width)) :
    (projector dim base width m)ᴴ = projector dim base width m :=
  bandProj_stride_conjTranspose dim base width m.val

theorem projector_idempotent (dim base width : Nat) (m : Fin (2 ^ width)) :
    projector dim base width m * projector dim base width m = projector dim base width m :=
  bandProj_stride_mul_self dim base width m.val

theorem projector_basis {dim base width : Nat} (h : base + width ≤ dim)
    (m : Fin (2 ^ width)) (a : BasisFn) :
    projector dim base width m * f_to_vec dim a =
      (if ewWord base width a = m.val then (1 : ℂ) else 0) • f_to_vec dim a :=
  bandProj_stride_mul_f_to_vec h m.val m.isLt a

theorem projector_sum {dim base width : Nat} (h : base + width ≤ dim) :
    (∑ m, projector dim base width m) = 1 := by
  apply ext_of_mul_basis
  intro j
  rw [basis_vector_eq_f_to_vec_nat dim j.val j.isLt, Matrix.sum_mul, Matrix.one_mul]
  simp_rw [projector_basis h]
  let k : Fin (2 ^ width) :=
    ⟨ewWord base width (nat_to_funbool dim j.val), bitWord_lt _ width⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro m _ hmk
    have hm : ewWord base width (nat_to_funbool dim j.val) ≠ m.val := by
      intro he
      exact hmk (Fin.ext he.symm)
    simp [hm]
  · simp

theorem projector_orthogonal {dim base width : Nat} (h : base + width ≤ dim)
    (m n : Fin (2 ^ width)) (hmn : m ≠ n) :
    projector dim base width m * projector dim base width n = 0 := by
  apply ext_of_mul_basis
  intro j
  rw [basis_vector_eq_f_to_vec_nat dim j.val j.isLt, Matrix.mul_assoc,
    projector_basis h, Matrix.mul_smul, projector_basis h, Matrix.zero_mul]
  by_cases hn : ewWord base width (nat_to_funbool dim j.val) = n.val
  · have hm : ewWord base width (nat_to_funbool dim j.val) ≠ m.val := by
      intro he
      exact hmn (Fin.ext (he.symm.trans hn))
    rw [ite_eq_left hn, ite_eq_right hm]
    simp
  · simp [hn]

theorem branch_smul (dim base width : Nat) (m : Fin (2 ^ width))
    (a : ℂ) (rho : DensityMat dim) :
    branch dim base width m (a • rho) = a • branch dim base width m rho := by
  simp only [branch, Matrix.mul_smul, Matrix.smul_mul]

theorem branch_trace (dim base width : Nat) (m : Fin (2 ^ width))
    (rho : DensityMat dim) :
    Matrix.trace (branch dim base width m rho) =
      bandReadsProb dim (strideWires base 1 width) m.val rho := by
  rw [branch, projector_hermitian, Matrix.trace_mul_cycle, projector_idempotent]
  rfl

theorem branch_branch {dim base width : Nat} (h : base + width ≤ dim)
    (m n : Fin (2 ^ width)) (rho : DensityMat dim) :
    branch dim base width m (branch dim base width n rho) =
      if m = n then branch dim base width m rho else 0 := by
  by_cases hmn : m = n
  · subst n
    simp only [ite_true, branch, projector_hermitian]
    calc
      _ = (projector dim base width m * projector dim base width m) * rho *
          (projector dim base width m * projector dim base width m) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [projector_idempotent]
  · rw [ite_eq_right hmn]
    unfold branch
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projector_orthogonal h m n hmn]
    simp

/-- Dephasing produces a classical record state, including zero and unnormalized inputs. -/
theorem sum_branches_classical {dim base width : Nat} (h : base + width ≤ dim)
    (rho : DensityMat dim) :
    ClassicalOn dim base width (∑ n, branch dim base width n rho) := by
  unfold ClassicalOn
  apply Finset.sum_congr rfl
  intro m _
  simp only [branch, Matrix.mul_sum, Matrix.sum_mul]
  change branch dim base width m rho =
    ∑ n, branch dim base width m (branch dim base width n rho)
  simp_rw [branch_branch h]
  simp

/-- Complete conditional branches plus classical reconstruction determine the whole state. -/
theorem eq_of_classical_branches {dim base width : Nat} {rho sigma : DensityMat dim}
    (hr : ClassicalOn dim base width rho) (hs : ClassicalOn dim base width sigma)
    (hb : ∀ m, branch dim base width m rho = branch dim base width m sigma) : rho = sigma := by
  calc rho = ∑ m, branch dim base width m rho := hr
    _ = ∑ m, branch dim base width m sigma := Finset.sum_congr rfl (fun m _ ↦ hb m)
    _ = sigma := hs.symm

/-- A channel consumes every branch through the existing linear density semantics. -/
theorem channel_of_branches {dim base width : Nat} (C : BaseCom dim)
    (rho : DensityMat dim) (sigma : Fin (2 ^ width) → DensityMat dim)
    (hr : ClassicalOn dim base width rho)
    (hc : ∀ m, c_eval C (branch dim base width m rho) = sigma m) :
    c_eval C rho = ∑ m, sigma m := by
  rw [hr, c_eval_finset_sum]
  exact Finset.sum_congr rfl (fun m _ ↦ hc m)

/-- Source branch factors multiply the target trace; no normalization is implicit. -/
theorem born_weight_of_branch {dim base width : Nat} (m : Fin (2 ^ width))
    (rho sigma : DensityMat dim) (p : ℂ) (hb : branch dim base width m rho = p • sigma) :
    bandReadsProb dim (strideWires base 1 width) m.val rho = p * Matrix.trace sigma := by
  rw [← branch_trace, hb, Matrix.trace_smul, smul_eq_mul]

/-- Only a unit-trace target turns a branch coefficient into its absolute Born weight. -/
theorem born_weight_of_normalized_branch {dim base width : Nat} (m : Fin (2 ^ width))
    (rho sigma : DensityMat dim) (p : ℂ) (hb : branch dim base width m rho = p • sigma)
    (hs : Matrix.trace sigma = 1) :
    bandReadsProb dim (strideWires base 1 width) m.val rho = p := by
  rw [born_weight_of_branch m rho sigma p hb, hs, mul_one]

/-- Positive states with equal trace and identical diagonal branches can still differ.
The first witness retains coherence between the two readings; the second is their mixture. -/
theorem diagonal_branches_are_insufficient :
    ∃ rho sigma : Matrix (Fin 2) (Fin 2) ℂ,
      rho.PosSemidef ∧ sigma.PosSemidef ∧ Matrix.trace rho = Matrix.trace sigma ∧
      (∀ m : Fin 2,
        let P := Matrix.diagonal (fun i : Fin 2 ↦ if i = m then (1 : ℂ) else 0)
        P * rho * Pᴴ = P * sigma * Pᴴ) ∧ rho ≠ sigma := by
  let rho : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  refine ⟨rho, 1, ?_, ?_, ?_, ?_, ?_⟩
  · let v : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    have hr : rho = v * vᴴ := by
      ext i j
      simp [rho, v, Matrix.mul_apply]
    rw [hr]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · exact posSemidef_of_proj (Matrix.conjTranspose_one) (Matrix.one_mul _)
  · simp [rho, Matrix.trace, Matrix.diag_apply]
  · intro m
    ext i j
    fin_cases m <;> fin_cases i <;> fin_cases j <;>
      norm_num [rho, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · intro he
    have he01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) he
    norm_num [rho] at he01

#verify_clean projector_hermitian
#verify_clean projector_idempotent
#verify_clean projector_basis
#verify_clean projector_sum
#verify_clean projector_orthogonal
#verify_clean branch_smul
#verify_clean branch_trace
#verify_clean branch_branch
#verify_clean sum_branches_classical
#verify_clean eq_of_classical_branches
#verify_clean channel_of_branches
#verify_clean born_weight_of_branch
#verify_clean born_weight_of_normalized_branch
#verify_clean diagonal_branches_are_insufficient

end FormalRV.QParamSpec.Hoare.RecordPartition
