import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QPE.ControlledGates

/-!
# Unitary frames from existing matrix freshness

A unitary need not permute computational basis states to preserve assertions on untouched
wires. The existing freshness theorem commutes its matrix with each named cell projector.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.CallFrame
open Matrix

/-- Existing gate freshness commutes with every projector in a cell assertion. -/
theorem cellsProj_commutes_fresh {dim : Nat} (u : BaseUCom dim) (L : List (Nat × Bool))
    (hfresh : ∀ p ∈ L, BaseUCom.is_fresh p.1 u) :
    cellsProj dim L * uc_eval u = uc_eval u * cellsProj dim L := by
  induction L with
  | nil => simp [cellsProj]
  | cons p ps ih =>
      have hp := FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh p.1 u
        (hfresh p (by simp)) (BaseUCom.bool_to_matrix p.2)
      have ht := ih (fun q hq ↦ hfresh q (by simp [hq]))
      change (BaseUCom.proj p.1 dim p.2 * cellsProj dim ps) * uc_eval u =
        uc_eval u * (BaseUCom.proj p.1 dim p.2 * cellsProj dim ps)
      rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc]
      change (pad_u dim p.1 (BaseUCom.bool_to_matrix p.2) * uc_eval u) * _ = _
      rw [hp, Matrix.mul_assoc]
      rfl

/-- A unitary command preserves an arbitrary supported matrix on wires it does not touch. -/
theorem frame_embedU {dim : Nat} (u : BaseUCom dim) (L : List (Nat × Bool))
    (hfresh : ∀ p ∈ L, BaseUCom.is_fresh p.1 u) :
    Triple (satCells dim L) (Com.embedU u) (satCells dim L) := by
  have hc := cellsProj_commutes_fresh u L hfresh
  have hct := congrArg Matrix.conjTranspose hc
  simp only [Matrix.conjTranspose_mul] at hct
  intro ρ hρ
  change cellsProj dim L * (uc_eval u * ρ * (uc_eval u)ᴴ) * (cellsProj dim L)ᴴ = _
  calc
    _ = (cellsProj dim L * uc_eval u) * ρ * ((uc_eval u)ᴴ * (cellsProj dim L)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = (uc_eval u * cellsProj dim L) * ρ * ((cellsProj dim L)ᴴ * (uc_eval u)ᴴ) := by
      rw [hc, hct]
    _ = uc_eval u * (cellsProj dim L * ρ * (cellsProj dim L)ᴴ) * (uc_eval u)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hρ]; rfl

end FormalRV.QParamSpec.Hoare
