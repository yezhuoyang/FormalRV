import FormalRV.QParamSpec.Hoare.RecordJointSelection
import FormalRV.QParamSpec.Hoare.RecordChannelFrame

/-! Finite collections of the existing record projectors. These lemmas support
parameter-dependent collections; they do not add syntax or assert a paper row. -/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordCollection

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open RecordJointSelection RecordChannelFrame

noncomputable def select (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (conditions : List (Band × SExpr)) (rho : DensityMat dim) : DensityMat dim :=
  conditions.foldl (fun state condition ↦ selectedRecord de fuel c dim condition state) rho

theorem select_nil (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rho : DensityMat dim) : select de fuel c dim [] rho = rho := rfl

theorem select_cons (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (condition : Band × SExpr) (conditions : List (Band × SExpr))
    (rho : DensityMat dim) :
    select de fuel c dim (condition :: conditions) rho =
      select de fuel c dim conditions (selectedRecord de fuel c dim condition rho) := rfl

theorem select_preserves_classical (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ws : List Nat) (conditions : List (Band × SExpr))
    (hw : ∀ w ∈ ws, w < dim)
    (hc : ∀ condition ∈ conditions, ∀ w ∈ condition.1.wires de fuel c, w < dim)
    (rho : DensityMat dim) (hr : ClassicalOnWires dim ws rho) :
    ClassicalOnWires dim ws (select de fuel c dim conditions rho) := by
  induction conditions generalizing rho with
  | nil => exact hr
  | cons condition conditions ih =>
    rw [select_cons]
    exact ih (fun b hb ↦ hc b (List.mem_cons_of_mem _ hb)) _
      (selected_preserves_classical de fuel c dim ws condition hw
        (hc condition (List.mem_cons_self)) rho hr)

theorem select_channel (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (conditions : List (Band × SExpr)) (C : BaseCom dim)
    (ha : ∀ condition ∈ conditions, ∀ w ∈ condition.1.wires de fuel c, ComAvoids w C)
    (rho : DensityMat dim) :
    select de fuel c dim conditions (c_eval C rho) =
      c_eval C (select de fuel c dim conditions rho) := by
  induction conditions generalizing rho with
  | nil => rfl
  | cons condition conditions ih =>
    rw [select_cons, select_cons,
      selected_channel de fuel c dim condition C (ha condition (List.mem_cons_self))]
    exact ih (fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)) _

/-- Sum all readings of every band, using only the maintained band projectors. -/
noncomputable def reconstruct (dim : Nat) (bands : List (List Nat))
    (rho : DensityMat dim) : DensityMat dim :=
  match bands with
  | [] => rho
  | ws :: rest => ∑ m : Fin (2 ^ ws.length),
      reconstruct dim rest
        (bandProj dim ws (Nat.testBit m.val) * rho * (bandProj dim ws (Nat.testBit m.val))ᴴ)

theorem reconstruction (dim : Nat) (bands : List (List Nat))
    (hw : ∀ ws ∈ bands, ∀ w ∈ ws, w < dim)
    (rho : DensityMat dim) (hr : ∀ ws ∈ bands, ClassicalOnWires dim ws rho) :
    reconstruct dim bands rho = rho := by
  induction bands generalizing rho with
  | nil => rfl
  | cons ws rest ih =>
    simp only [reconstruct]
    calc
      _ = ∑ m : Fin (2 ^ ws.length), bandProj dim ws (Nat.testBit m.val) * rho *
          (bandProj dim ws (Nat.testBit m.val))ᴴ := by
        refine Finset.sum_congr rfl (fun m _ ↦ ?_)
        apply ih (fun vs hv ↦ hw vs (List.mem_cons_of_mem _ hv))
        intro vs hv
        exact classicalOn_sandwich dim vs _
          (fun n ↦ projectors_commute dim ws vs _ _ (hw ws List.mem_cons_self)
            (hw vs (List.mem_cons_of_mem _ hv))) rho
          (hr vs (List.mem_cons_of_mem _ hv))
      _ = rho := (hr ws List.mem_cons_self).symm

#verify_clean select_nil
#verify_clean select_cons
#verify_clean select_preserves_classical
#verify_clean select_channel
#verify_clean reconstruction

end FormalRV.QParamSpec.Hoare.RecordCollection
