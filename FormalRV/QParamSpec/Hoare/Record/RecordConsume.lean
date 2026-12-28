import FormalRV.QParamSpec.Hoare.Record.RecordPartition

/-!
# Consuming a Hoare row on every record branch

This module consumes a supplied Hoare row on every classical record branch and recombines the
branches by the linearity of the channel (`triple_of_branches`, `sequence_of_branches`,
`output_of_branch_rows`). Reconstruction is a premise; diagonal branch facts alone cannot supply it.
The consumer never invokes an implementation of the callee.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPartition

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom

/-- Each projected input satisfies the corresponding supplied row's input assertion. -/
theorem triple_of_branches {dim base width : Nat} {P Q : Predicate dim}
    {Pm Qm : Fin (2 ^ width) → Predicate dim} {C : BaseCom dim}
    (hclassical : ∀ rho, P rho → ClassicalOn dim base width rho)
    (hinputs : ∀ rho, P rho → ∀ m, Pm m (branch dim base width m rho))
    (rows : ∀ m, Triple (Pm m) C (Qm m))
    (hcombine : ∀ states : Fin (2 ^ width) → DensityMat dim,
      (∀ m, Qm m (states m)) → Q (∑ m, states m)) : Triple P C Q := by
  intro rho hp
  have hsum := channel_of_branches C rho
    (fun m ↦ c_eval C (branch dim base width m rho)) (hclassical rho hp) (fun _ ↦ rfl)
  rw [hsum]
  exact hcombine _ (fun m ↦ rows m _ (hinputs rho hp m))

/-- Sequence through a measured row using its classical reconstruction and every callee row. -/
theorem sequence_of_branches {dim base width : Nat} {P Q : Predicate dim}
    {Pm Qm : Fin (2 ^ width) → Predicate dim} {A C : BaseCom dim}
    (first : Triple P A (fun rho ↦ ClassicalOn dim base width rho ∧
      ∀ m, Pm m (branch dim base width m rho)))
    (rows : ∀ m, Triple (Pm m) C (Qm m))
    (hcombine : ∀ states : Fin (2 ^ width) → DensityMat dim,
      (∀ m, Qm m (states m)) → Q (∑ m, states m)) : Triple P (.useq A C) Q := by
  exact Triple.seq first
    (triple_of_branches (fun _ hp ↦ hp.1) (fun _ hp ↦ hp.2) rows hcombine)

/-- Exact branch outputs can be recombined without a positivity or normalization assumption. -/
theorem output_of_branch_rows {dim base width : Nat} {rho : DensityMat dim}
    {Pm : Fin (2 ^ width) → Predicate dim} {C : BaseCom dim}
    (target : Fin (2 ^ width) → DensityMat dim)
    (hclassical : ClassicalOn dim base width rho)
    (hinputs : ∀ m, Pm m (branch dim base width m rho))
    (rows : ∀ m, Triple (Pm m) C (fun sigma ↦ sigma = target m)) :
    c_eval C rho = ∑ m, target m := by
  exact channel_of_branches C rho target hclassical (fun m ↦ rows m _ (hinputs m))

#verify_clean triple_of_branches
#verify_clean sequence_of_branches
#verify_clean output_of_branch_rows

end FormalRV.QParamSpec.Hoare.RecordPartition
