import FormalRV.QParamSpec.Hoare.Record.RecordConsume

/-!
# Conditional branches and forgotten old records

This module proves that conditional branches commute with forgetting disjoint old records
(`branch_forgetRest_comm`, `branch_marginal_transport`, `forgotten_branches_reconstruct`,
`classical_forgetRest`). Callee rows may specify only the retained output; `marginal_of_branch_rows`
and `common_marginal_of_branch_rows` recombine those marginals without inventing an exact distribution
for discarded records. All forgetting is the shared reset channel.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPartition

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest bandProj)
open FormalRV.QParamSpec.BasisRail (strideWires)

theorem branch_forgetRest_comm (dim base width : Nat) (rs : List Nat)
    (hdis : ∀ w ∈ rs, ∀ q ∈ strideWires base 1 width, q ≠ w)
    (m : Fin (2 ^ width)) (rho : DensityMat dim) :
    branch dim base width m (forgetRest dim rs rho) =
      forgetRest dim rs (branch dim base width m rho) := by
  exact (forgetRest_conj_comm (projector dim base width m) rs
    (fun w hw ↦ PadComm.bandProj _ (Nat.testBit m.val) (hdis w hw)) rho).symm

theorem branch_marginal_transport (dim base width : Nat) (rs : List Nat)
    (hdis : ∀ w ∈ rs, ∀ q ∈ strideWires base 1 width, q ≠ w)
    (m : Fin (2 ^ width)) (rho sigma : DensityMat dim)
    (h : forgetRest dim rs rho = forgetRest dim rs sigma) :
    forgetRest dim rs (branch dim base width m rho) =
      forgetRest dim rs (branch dim base width m sigma) := by
  rw [← branch_forgetRest_comm dim base width rs hdis,
    ← branch_forgetRest_comm dim base width rs hdis, h]

theorem forgotten_branches_reconstruct (dim base width : Nat) (rs : List Nat)
    (rho : DensityMat dim) (hc : ClassicalOn dim base width rho) :
    forgetRest dim rs rho = ∑ m, forgetRest dim rs (branch dim base width m rho) := by
  calc
    forgetRest dim rs rho = forgetRest dim rs (∑ m, branch dim base width m rho) :=
      congrArg (forgetRest dim rs) hc
    _ = _ := c_eval_finset_sum _ _ _

theorem classical_forgetRest (dim base width : Nat) (rs : List Nat)
    (hdis : ∀ w ∈ rs, ∀ q ∈ strideWires base 1 width, q ≠ w)
    (rho : DensityMat dim) (hc : ClassicalOn dim base width rho) :
    ClassicalOn dim base width (forgetRest dim rs rho) := by
  change forgetRest dim rs rho = ∑ m, branch dim base width m (forgetRest dim rs rho)
  calc
    forgetRest dim rs rho = ∑ m, forgetRest dim rs (branch dim base width m rho) :=
      forgotten_branches_reconstruct dim base width rs rho hc
    _ = _ := Finset.sum_congr rfl (fun m _ ↦
      (branch_forgetRest_comm dim base width rs hdis m rho).symm)

/-- Every branch uses its supplied callee row, with only the retained output required. -/
theorem marginal_of_branch_rows {dim base width : Nat} {rho : DensityMat dim}
    {Pm : Fin (2 ^ width) → Predicate dim} {C : BaseCom dim} (rs : List Nat)
    (target : Fin (2 ^ width) → DensityMat dim)
    (hclassical : ClassicalOn dim base width rho)
    (hinputs : ∀ m, Pm m (branch dim base width m rho))
    (rows : ∀ m, Triple (Pm m) C (fun sigma ↦ forgetRest dim rs sigma = target m)) :
    forgetRest dim rs (c_eval C rho) = ∑ m, target m := by
  have hsum := channel_of_branches C rho
    (fun m ↦ c_eval C (branch dim base width m rho)) hclassical (fun _ ↦ rfl)
  rw [hsum]
  change c_eval _ (∑ m, c_eval C (branch dim base width m rho)) = _
  rw [c_eval_finset_sum]
  exact Finset.sum_congr rfl (fun m _ ↦ rows m _ (hinputs m))

/-- Branch corrections giving one weighted marginal recombine when the weights sum to one. -/
theorem common_marginal_of_branch_rows {dim base width : Nat} {rho : DensityMat dim}
    {Pm : Fin (2 ^ width) → Predicate dim} {C : BaseCom dim} (rs : List Nat)
    (target : DensityMat dim) (p : Fin (2 ^ width) → ℂ)
    (hclassical : ClassicalOn dim base width rho)
    (hinputs : ∀ m, Pm m (branch dim base width m rho))
    (rows : ∀ m, Triple (Pm m) C (fun sigma ↦ forgetRest dim rs sigma = p m • target))
    (hweights : ∑ m, p m = 1) : forgetRest dim rs (c_eval C rho) = target := by
  rw [marginal_of_branch_rows rs (fun m ↦ p m • target) hclassical hinputs rows,
    ← Finset.sum_smul, hweights, one_smul]

#verify_clean branch_forgetRest_comm
#verify_clean branch_marginal_transport
#verify_clean forgotten_branches_reconstruct
#verify_clean classical_forgetRest
#verify_clean marginal_of_branch_rows
#verify_clean common_marginal_of_branch_rows

end FormalRV.QParamSpec.Hoare.RecordPartition
