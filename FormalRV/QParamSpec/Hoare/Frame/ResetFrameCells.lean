import FormalRV.QParamSpec.Hoare.Frame.ResetFrame

/-!
# Cell support across commands that avoid the cells

This module proves that cell support is preserved by any command that never touches the cells' wires
(`c_eval_cellsProj_conj_of_avoids`, `satCells_frame_of_avoids`), and in particular by the reset
chain that implements `forgetRest` (`ComAvoids.resetAt`, `ComAvoids.resetChain`,
`satCells_forgetRest`). Together with `satCells_of_forgetRest` this transports a basis-writer
`ensures` both ways across the forgetting of an unrelated record band.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt resetChain forgetRest forgetRest_cons)
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_nil cellsProj_cons)
open FormalRV.QParamSpec.CallFrame (satCells)
open Matrix

/-- Conjugation by the projector of a cell list commutes with any command avoiding its wires. -/
theorem c_eval_cellsProj_conj_of_avoids {dim : Nat} {C : BaseCom dim}
    (L : List (Nat × Bool)) (h : ∀ p ∈ L, ComAvoids p.1 C) (ρ : DensityMat dim) :
    c_eval C (cellsProj dim L * ρ * (cellsProj dim L)ᴴ)
      = cellsProj dim L * c_eval C ρ * (cellsProj dim L)ᴴ := by
  induction L generalizing ρ with
  | nil => simp [cellsProj_nil]
  | cons p L ih =>
    rw [cellsProj_cons, Matrix.conjTranspose_mul]
    have hp := h p List.mem_cons_self
    have hL : ∀ q ∈ L, ComAvoids q.1 C := fun q hq => h q (List.mem_cons_of_mem _ hq)
    calc c_eval C (BaseUCom.proj p.1 dim p.2 * cellsProj dim L * ρ *
          ((cellsProj dim L)ᴴ * (BaseUCom.proj p.1 dim p.2)ᴴ))
        = c_eval C (BaseUCom.proj p.1 dim p.2 *
            (cellsProj dim L * ρ * (cellsProj dim L)ᴴ) * (BaseUCom.proj p.1 dim p.2)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = BaseUCom.proj p.1 dim p.2 * c_eval C (cellsProj dim L * ρ * (cellsProj dim L)ᴴ) *
            (BaseUCom.proj p.1 dim p.2)ᴴ := by
          rw [FormalRV.Framework.proj_eq_pad]
          exact c_eval_pad_conj_of_avoids hp _ _
      _ = BaseUCom.proj p.1 dim p.2 * (cellsProj dim L * c_eval C ρ * (cellsProj dim L)ᴴ) *
            (BaseUCom.proj p.1 dim p.2)ᴴ := by rw [ih hL]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The frame rule for cell support: a command avoiding every cell wire preserves `satCells`. -/
theorem satCells_frame_of_avoids {dim : Nat} {C : BaseCom dim}
    (L : List (Nat × Bool)) (h : ∀ p ∈ L, ComAvoids p.1 C) :
    Triple (satCells dim L) C (satCells dim L) := by
  intro ρ hρ
  unfold satCells at hρ ⊢
  rw [← c_eval_cellsProj_conj_of_avoids L h ρ, hρ]

theorem ComAvoids.resetAt {dim : Nat} (w r : Nat) (hr : r ≠ w) :
    ComAvoids w (resetAt dim r) :=
  ComAvoids.meas r hr (ComAvoids.embedU _ (Ne.symm hr)) ComAvoids.cskip

theorem ComAvoids.resetChain {dim : Nat} (w : Nat) (rs : List Nat) (h : ∀ r ∈ rs, r ≠ w) :
    ComAvoids w (resetChain dim rs) := by
  induction rs with
  | nil => exact ComAvoids.cskip
  | cons r t ih =>
    exact ComAvoids.useq (ComAvoids.resetAt w r (h r List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Forgetting a record band disjoint from the cells preserves their support. -/
theorem satCells_forgetRest {dim : Nat} (L : List (Nat × Bool)) (rs : List Nat)
    (hdis : ∀ p ∈ L, ∀ w ∈ rs, p.1 ≠ w) (ρ : DensityMat dim) (h : satCells dim L ρ) :
    satCells dim L (forgetRest dim rs ρ) :=
  satCells_frame_of_avoids L
    (fun p hp => ComAvoids.resetChain p.1 rs (fun w hw => (hdis p hp w hw).symm)) ρ h

#verify_clean c_eval_cellsProj_conj_of_avoids
#verify_clean satCells_frame_of_avoids
#verify_clean ComAvoids.resetAt
#verify_clean ComAvoids.resetChain
#verify_clean satCells_forgetRest

end FormalRV.QParamSpec.Hoare
