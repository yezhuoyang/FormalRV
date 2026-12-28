import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume
import FormalRV.QParamSpec.Hoare.Record.RecordChannelFrame
import FormalRV.QParamSpec.Hoare.Record.RecordPartition

/-!
# Cascade row after a selected record branch

This module consumes a coherent `cxCascade` row after a selected record branch, retaining only the
marginal promised by the preceding row: `branch_channel`, `classical_channel` and `row_on_selected`.
It transports the final address uncopies without assuming a distribution on discarded arithmetic
scratch.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareCascadeConditionalConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCascade (cascActS)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareCascadeContract (Geometry context)
open SemanticProof (gDefs gCxCascReq)
open RecordPartition (branch ClassicalOn)

theorem branch_channel {dim : Nat} (C : BaseCom dim) (base width : Nat)
    (ha : ∀ q ∈ strideWires base 1 width, ComAvoids q C)
    (rho : DensityMat dim) (m : Fin (2 ^ width)) :
    branch dim base width m (c_eval C rho) = c_eval C (branch dim base width m rho) :=
  (RecordChannelFrame.channel_band C _ ha _ rho).symm

theorem classical_channel {dim : Nat} (C : BaseCom dim) (base width : Nat)
    (ha : ∀ q ∈ strideWires base 1 width, ComAvoids q C)
    (rho : DensityMat dim) (hc : ClassicalOn dim base width rho) :
    ClassicalOn dim base width (c_eval C rho) := by
  change c_eval C rho = ∑ m : Fin (2 ^ width), branch dim base width m (c_eval C rho)
  calc
    _ = c_eval C (∑ m : Fin (2 ^ width), branch dim base width m rho) := congrArg (c_eval C) hc
    _ = _ := by
      rw [c_eval_finset_sum]
      exact Finset.sum_congr rfl (fun m _ ↦ (branch_channel C base width ha rho m).symm)

theorem row_on_selected (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (base width : Nat) (rs : List Nat) (C : BaseCom (v "dim"))
    (ha : ∀ q ∈ strideWires base 1 width, ComAvoids q C)
    (hr : ∀ q ∈ rs, ComAvoids q C)
    (row : Block gCxCascReq gDefs (F + (v "n" + 1)) (context c v) (v "dim") C)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool) (weight : ℂ)
    (rho : DensityMat (v "dim")) (hc : ClassicalOn (v "dim") base width rho)
    (m : Fin (2 ^ width))
    (he : forgetRest (v "dim") rs (branch (v "dim") base width m rho) =
      forgetRest (v "dim") rs (weight • superOf (v "dim") S a f)) :
    ClassicalOn (v "dim") base width (c_eval C rho) ∧
    forgetRest (v "dim") rs (branch (v "dim") base width m (c_eval C rho)) =
      forgetRest (v "dim") rs (weight • superOf (v "dim") S a (fun x ↦
        cascActS (v "cBase") (v "cStride") (v "tBase") (v "tStride") (v "n") (f x))) := by
  refine ⟨classical_channel C base width ha rho hc, ?_⟩
  rw [branch_channel C base width ha rho m, ← c_eval_forgetRest_comm rs hr, he,
    c_eval_forgetRest_comm rs hr, c_eval_smul,
    HoareCascadeConsume.row_on_superposition F c v h S a f C row]

#verify_clean branch_channel
#verify_clean classical_channel
#verify_clean row_on_selected

end FormalRV.Audit.Gidney2025.HoareCascadeConditionalConsume
