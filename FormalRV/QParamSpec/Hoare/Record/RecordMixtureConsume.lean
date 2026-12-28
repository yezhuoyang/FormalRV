import FormalRV.QParamSpec.Hoare.Record.RecordFrame
import FormalRV.QParamSpec.Hoare.Record.RecordFamily

/-!
# Conditional callee rows on the scratch-record mixture

This module consumes conditional callee rows on the explicit scratch-record mixture
(`classical_sum`, `row_on_sum`). Each component keeps its given weight; there is no normalization
assumption. The branch equations concern only the declared retained marginal.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordMixtureConsume

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest)
open RecordPartition (ClassicalOn branch branch_smul branch_sum)

theorem classical_sum {I : Type} (dim base width : Nat) (S : Finset I)
    (p : I → ℂ) (rho : I → DensityMat dim)
    (hc : ∀ i ∈ S, ClassicalOn dim base width (rho i)) :
    ClassicalOn dim base width (∑ i ∈ S, p i • rho i) := by
  change (∑ i ∈ S, p i • rho i) =
    ∑ m : Fin (2 ^ width), branch dim base width m (∑ i ∈ S, p i • rho i)
  simp_rw [branch_sum, branch_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [← Finset.smul_sum, ← hc i hi]

theorem row_on_sum {I : Type} (dim base width : Nat) (C : BaseCom dim)
    (S : Finset I) (p : I → ℂ) (rho : I → DensityMat dim) (rs : List Nat)
    (m : Fin (2 ^ width)) (target : I → DensityMat dim)
    (P : I → Predicate dim) (hin : ∀ i ∈ S, P i (rho i))
    (rows : ∀ i ∈ S, Triple (P i) C (fun sigma ↦
      ClassicalOn dim base width sigma ∧
        forgetRest dim rs (branch dim base width m sigma) = target i)) :
    ClassicalOn dim base width (c_eval C (∑ i ∈ S, p i • rho i)) ∧
      forgetRest dim rs (branch dim base width m (c_eval C (∑ i ∈ S, p i • rho i))) =
        ∑ i ∈ S, p i • target i := by
  have hr i hi := rows i hi _ (hin i hi)
  rw [c_eval_finset_sum]
  simp_rw [c_eval_smul]
  refine ⟨classical_sum dim base width S p _ (fun i hi ↦ (hr i hi).1), ?_⟩
  rw [branch_sum]
  simp_rw [branch_smul]
  change c_eval _ (∑ i ∈ S, p i • branch dim base width m (c_eval C (rho i))) = _
  rw [c_eval_finset_sum]
  simp_rw [c_eval_smul]
  exact Finset.sum_congr rfl (fun i hi ↦ congrArg (fun r ↦ p i • r) (hr i hi).2)

#verify_clean classical_sum
#verify_clean row_on_sum

end FormalRV.QParamSpec.Hoare.RecordMixtureConsume
