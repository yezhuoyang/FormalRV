import FormalRV.QParamSpec.Hoare.Record.RecordPackedSequence
import FormalRV.QParamSpec.Hoare.Record.RecordMarginalRow

/-!
# Conditional rows on ordered bands with retained scratch

This module composes conditional rows on ordered record bands across retained old scratch:
`branch_smul` and `branch_forget` are the branch lemmas, and `conditional_scaled` and
`conditional_marginal` the composition results.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPackedMarginal

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open RecordPackedSequence (branch)
open RecordMarginalRow (forget_comm)

theorem branch_smul (dim : Nat) (ws : List Nat) (m : Nat) (p : ℂ)
    (rho : DensityMat dim) : branch dim ws m (p • rho) = p • branch dim ws m rho := by
  simp only [branch, Matrix.mul_smul, Matrix.smul_mul]

theorem branch_forget (dim : Nat) (ws before : List Nat)
    (hdis : ∀ w ∈ before, ∀ q ∈ ws, q ≠ w) (m : Nat) (rho : DensityMat dim) :
    branch dim ws m (forgetRest dim before rho) =
      forgetRest dim before (branch dim ws m rho) :=
  (forgetRest_conj_comm (bandProj dim ws m.testBit) before
    (fun w hw ↦ PadComm.bandProj _ m.testBit (hdis w hw)) rho).symm

/-- Retain a caller's density weight on every selected result, with no normalization step. -/
theorem conditional_scaled {dim : Nat} (C : BaseCom dim) (ws after : List Nat)
    (input : DensityMat dim) (output : Fin (2 ^ ws.length) → DensityMat dim) (p : ℂ)
    (hc : ∀ rho, ClassicalOnWires dim ws (c_eval C rho))
    (row : Triple (fun rho ↦ rho = input) C (fun rho ↦
      ClassicalOnWires dim ws rho ∧ ∀ m : Fin (2 ^ ws.length),
        forgetRest dim after (branch dim ws m.val rho) = forgetRest dim after (output m))) :
    Triple (fun rho ↦ rho = p • input) C (fun rho ↦
      ClassicalOnWires dim ws rho ∧ ∀ m : Fin (2 ^ ws.length),
        forgetRest dim after (branch dim ws m.val rho) =
          forgetRest dim after (p • output m)) := by
  intro rho hin
  subst rho
  refine ⟨hc _, ?_⟩
  intro m
  have hscale (sigma : DensityMat dim) :
      forgetRest dim after (p • sigma) = p • forgetRest dim after sigma :=
    c_eval_smul _ p sigma
  rw [c_eval_smul, branch_smul, hscale, hscale, (row input rfl).2 m]

/-- Full-state classicality is proved from the command, never inferred from a marginal. -/
theorem conditional_marginal {dim : Nat} (C : BaseCom dim) (ws before after : List Nat)
    (input : DensityMat dim) (output : Fin (2 ^ ws.length) → DensityMat dim)
    (ha : ∀ w ∈ before, ComAvoids w C)
    (hdis : ∀ w ∈ before, ∀ q ∈ ws, q ≠ w)
    (hc : ∀ rho, ClassicalOnWires dim ws (c_eval C rho))
    (row : Triple (fun rho ↦ rho = input) C (fun rho ↦
      ClassicalOnWires dim ws rho ∧ ∀ m : Fin (2 ^ ws.length),
        forgetRest dim after (branch dim ws m.val rho) = forgetRest dim after (output m))) :
    Triple (fun rho ↦ forgetRest dim before rho = forgetRest dim before input) C
      (fun rho ↦ ClassicalOnWires dim ws rho ∧ ∀ m : Fin (2 ^ ws.length),
        forgetRest dim (after ++ before) (branch dim ws m.val rho) =
          forgetRest dim (after ++ before) (output m)) := by
  intro rho hin
  refine ⟨hc rho, ?_⟩
  intro m
  have hm : forgetRest dim before (c_eval C rho) =
      forgetRest dim before (c_eval C input) := by
    rw [← c_eval_forgetRest_comm before ha, ← c_eval_forgetRest_comm before ha, hin]
  have hs : forgetRest dim before (branch dim ws m.val (c_eval C rho)) =
      forgetRest dim before (branch dim ws m.val (c_eval C input)) := by
    rw [← branch_forget dim ws before hdis, ← branch_forget dim ws before hdis, hm]
  have hr := (row input rfl).2 m
  simp only [forgetRest_append]
  calc
    _ = forgetRest dim after (forgetRest dim before
        (branch dim ws m.val (c_eval C rho))) := forget_comm dim before after _
    _ = forgetRest dim after (forgetRest dim before
        (branch dim ws m.val (c_eval C input))) := congrArg (forgetRest dim after) hs
    _ = forgetRest dim before (forgetRest dim after
        (branch dim ws m.val (c_eval C input))) := forget_comm dim after before _
    _ = _ := congrArg (forgetRest dim before) hr

#verify_clean branch_smul
#verify_clean branch_forget
#verify_clean conditional_scaled
#verify_clean conditional_marginal

end FormalRV.QParamSpec.Hoare.RecordPackedMarginal
