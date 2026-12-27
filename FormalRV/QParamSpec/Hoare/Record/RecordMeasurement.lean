import FormalRV.QParamSpec.Hoare.Record.RecordFamily

/-!
# Measurements produce classical record states

This module proves that a measurement whose branches avoid the measured record produces a classical
record state (`meas_as_branches`, `meas_classical`, `meas_selected`). This is a property of the command
semantics for arbitrary input matrices. It lets conditional row proofs establish reconstruction without
inspecting an earlier callee's internals.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPartition

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning (bandProj)
open FormalRV.QParamSpec.BasisRail (strideWires)

theorem projector_one (dim q : Nat) (m : Fin (2 ^ 1)) :
    projector dim q 1 m = BaseUCom.proj q dim (m.val.testBit 0) := by
  simp [projector, strideWires, bandProj, List.range_succ]

theorem branch_one_commute {dim q : Nat} {C : BaseCom dim} (h : ComAvoids q C)
    (m : Fin (2 ^ 1)) (rho : DensityMat dim) :
    branch dim q 1 m (c_eval C rho) = c_eval C (branch dim q 1 m rho) := by
  simp only [branch, projector_hermitian]
  simp only [projector_one]
  exact (c_eval_pad_two_sided_of_avoids h
    (BaseUCom.bool_to_matrix (m.val.testBit 0))
    (BaseUCom.bool_to_matrix (m.val.testBit 0)) rho).symm

theorem meas_as_branches {dim q : Nat} {A B : BaseCom dim}
    (ha : ComAvoids q A) (hb : ComAvoids q B) (rho : DensityMat dim) :
    c_eval (.meas q A B) rho = ∑ m : Fin (2 ^ 1),
      branch dim q 1 m (c_eval (if m.val = 0 then B else A) rho) := by
  change c_eval (.meas q A B) rho = ∑ m : Fin 2,
    branch dim q 1 m (c_eval (if m.val = 0 then B else A) rho)
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, ite_true,
    ite_eq_right (by decide : (1 : Nat) ≠ 0)]
  rw [branch_one_commute hb, branch_one_commute ha]
  simp only [branch, projector_one]
  exact add_comm
    (c_eval A (BaseUCom.proj q dim true * rho * (BaseUCom.proj q dim true)ᴴ))
    (c_eval B (BaseUCom.proj q dim false * rho * (BaseUCom.proj q dim false)ᴴ))

theorem meas_classical {dim q : Nat} (hq : q < dim) {A B : BaseCom dim}
    (ha : ComAvoids q A) (hb : ComAvoids q B) (rho : DensityMat dim) :
    ClassicalOn dim q 1 (c_eval (.meas q A B) rho) := by
  rw [meas_as_branches ha hb]
  simpa only [one_smul] using! weighted_branches_classical (by omega : q + 1 ≤ dim)
    (fun _ ↦ (1 : ℂ)) (fun m ↦ c_eval (if m.val = 0 then B else A) rho)

theorem meas_selected {dim q : Nat} (hq : q < dim) {A B : BaseCom dim}
    (ha : ComAvoids q A) (hb : ComAvoids q B) (rho : DensityMat dim)
    (m : Fin (2 ^ 1)) :
    branch dim q 1 m (c_eval (.meas q A B) rho) =
      branch dim q 1 m (c_eval (if m.val = 0 then B else A) rho) := by
  rw [meas_as_branches ha hb]
  simpa only [one_smul] using! select_weighted_branches (by omega : q + 1 ≤ dim) m
    (fun _ ↦ (1 : ℂ)) (fun n ↦ c_eval (if n.val = 0 then B else A) rho)

#verify_clean projector_one
#verify_clean branch_one_commute
#verify_clean meas_as_branches
#verify_clean meas_classical
#verify_clean meas_selected

end FormalRV.QParamSpec.Hoare.RecordPartition
