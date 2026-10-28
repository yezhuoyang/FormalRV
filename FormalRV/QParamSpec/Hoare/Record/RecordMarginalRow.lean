import FormalRV.QParamSpec.Hoare.Record.RecordFrame
import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame
import FormalRV.QParamSpec.Hoare.MarginalComposition

/-!
# Conditional callee rows with retained old scratch

This module consumes a conditional callee row while old scratch stays in the actual state. The reset
lemmas `reset_forget` and `forget_comm` support `conditional_scaled` and `conditional_marginal`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordMarginalRow

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (strideWires)
open RecordPartition

theorem reset_forget (dim q : Nat) (rs : List Nat) (rho : DensityMat dim) :
    c_eval (resetAt dim q) (forgetRest dim rs rho) =
      forgetRest dim rs (c_eval (resetAt dim q) rho) := by
  induction rs generalizing rho with
  | nil => rfl
  | cons r rs ih =>
    change c_eval (resetAt dim q) (forgetRest dim rs (c_eval (resetAt dim r) rho)) =
      forgetRest dim rs (c_eval (resetAt dim r) (c_eval (resetAt dim q) rho))
    exact (ih (c_eval (resetAt dim r) rho)).trans
      (congrArg (forgetRest dim rs) (resetAt_comm dim q r rho))

theorem forget_comm (dim : Nat) (xs ys : List Nat) (rho : DensityMat dim) :
    forgetRest dim xs (forgetRest dim ys rho) =
      forgetRest dim ys (forgetRest dim xs rho) := by
  induction xs generalizing rho with
  | nil => rfl
  | cons x xs ih =>
    change forgetRest dim xs (c_eval (resetAt dim x) (forgetRest dim ys rho)) =
      forgetRest dim ys (forgetRest dim xs (c_eval (resetAt dim x) rho))
    exact (congrArg (forgetRest dim xs) (reset_forget dim x ys rho)).trans
      (ih (c_eval (resetAt dim x) rho))

/-- A previous reading's density weight multiplies every new selected branch unchanged. -/
theorem conditional_scaled {dim base width : Nat} (C : BaseCom dim)
    (after : List Nat) (input : DensityMat dim)
    (output : Fin (2 ^ width) → DensityMat dim) (p : ℂ)
    (hc : ∀ rho, ClassicalOn dim base width (c_eval C rho))
    (row : Triple (fun rho ↦ rho = input) C (fun rho ↦
      ClassicalOn dim base width rho ∧ ∀ m,
        forgetRest dim after (branch dim base width m rho) =
          forgetRest dim after (output m))) :
    Triple (fun rho ↦ rho = p • input) C (fun rho ↦
      ClassicalOn dim base width rho ∧ ∀ m,
        forgetRest dim after (branch dim base width m rho) =
          forgetRest dim after (p • output m)) := by
  intro rho hin
  subst rho
  refine ⟨hc _, ?_⟩
  intro m
  have hscale (sigma : DensityMat dim) :
      forgetRest dim after (p • sigma) = p • forgetRest dim after sigma :=
    c_eval_smul _ p sigma
  rw [c_eval_smul, branch_smul, hscale, hscale, (row input rfl).2 m]

/-- The full-state classical premise must follow from the circuit, not from a marginal. -/
theorem conditional_marginal {dim base width : Nat} (C : BaseCom dim)
    (before after : List Nat) (input : DensityMat dim)
    (output : Fin (2 ^ width) → DensityMat dim)
    (ha : ∀ w ∈ before, ComAvoids w C)
    (hdis : ∀ w ∈ before, ∀ q ∈ strideWires base 1 width, q ≠ w)
    (hc : ∀ rho, ClassicalOn dim base width (c_eval C rho))
    (row : Triple (fun rho ↦ rho = input) C (fun rho ↦
      ClassicalOn dim base width rho ∧ ∀ m,
        forgetRest dim after (branch dim base width m rho) =
          forgetRest dim after (output m))) :
    Triple (fun rho ↦ forgetRest dim before rho = forgetRest dim before input) C
      (fun rho ↦ ClassicalOn dim base width rho ∧ ∀ m,
        forgetRest dim (after ++ before) (branch dim base width m rho) =
          forgetRest dim (after ++ before) (output m)) := by
  intro rho hin
  refine ⟨hc rho, ?_⟩
  intro m
  have hm : forgetRest dim before (c_eval C rho) =
      forgetRest dim before (c_eval C input) := by
    rw [← c_eval_forgetRest_comm before ha, ← c_eval_forgetRest_comm before ha, hin]
  have hs := branch_marginal_transport dim base width before hdis m _ _ hm
  have hr := (row input rfl).2 m
  simp only [forgetRest_append]
  calc
    _ = forgetRest dim after (forgetRest dim before
        (branch dim base width m (c_eval C rho))) := forget_comm dim before after _
    _ = forgetRest dim after (forgetRest dim before
        (branch dim base width m (c_eval C input))) := congrArg (forgetRest dim after) hs
    _ = forgetRest dim before (forgetRest dim after
        (branch dim base width m (c_eval C input))) := forget_comm dim after before _
    _ = _ := congrArg (forgetRest dim before) hr

#verify_clean reset_forget
#verify_clean forget_comm
#verify_clean conditional_scaled
#verify_clean conditional_marginal

end FormalRV.QParamSpec.Hoare.RecordMarginalRow
