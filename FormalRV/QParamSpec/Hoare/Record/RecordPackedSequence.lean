import FormalRV.QParamSpec.Hoare.Record.RecordPackedSelection

/-!
# Sequential conditional rows over two ordered bands

This module composes conditional Hoare rows while retaining both ordered record bands. It defines the
band `branch` (`branch_eq_selectedRecord`) and proves `classical_sum`, `high_reading_lt` and the
composition rule `conditional_sequence`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPackedSequence

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open RecordChannelFrame RecordPackedSelection

/-- The maintained record projector sandwich, with its wire list already evaluated. -/
noncomputable def branch (dim : Nat) (ws : List Nat) (m : Nat) (rho : DensityMat dim) :=
  bandProj dim ws m.testBit * rho * (bandProj dim ws m.testBit)ᴴ

theorem branch_eq_selectedRecord (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (given : Band × SExpr) (rho : DensityMat dim) :
    branch dim (given.1.wires de F c) (toN (SExpr.evalF de F c given.2)) rho =
      selectedRecord de F c dim given rho := rfl

theorem classical_sum {I : Type*} [Fintype I] (dim : Nat) (ws : List Nat)
    (rho : I → DensityMat dim) (hr : ∀ i, ClassicalOnWires dim ws (rho i)) :
    ClassicalOnWires dim ws (∑ i, rho i) := by
  change (∑ i, rho i) = ∑ m : Fin (2 ^ ws.length), branch dim ws m.val (∑ i, rho i)
  calc
    _ = ∑ i, ∑ m : Fin (2 ^ ws.length), branch dim ws m.val (rho i) :=
      Finset.sum_congr rfl (fun i _ ↦ hr i)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [branch, Finset.mul_sum, Finset.sum_mul]

theorem high_reading_lt (ws vs : List Nat) (k : Fin (2 ^ (ws ++ vs).length)) :
    k.val / 2 ^ ws.length < 2 ^ vs.length := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  simpa only [List.length_append, pow_add, Nat.mul_comm] using! k.isLt

/-- Both supplied rows are used at their intermediate states, including every old reading. -/
theorem conditional_sequence (dim : Nat) (ws vs : List Nat)
    (hw : ∀ w ∈ ws, w < dim) (hv : ∀ w ∈ vs, w < dim)
    (P : Predicate dim) (pre : Fin (2 ^ ws.length) → Predicate dim)
    (post : Fin (2 ^ ws.length) → Fin (2 ^ vs.length) → Predicate dim)
    (A C : BaseCom dim) (ha : ∀ w ∈ ws, ComAvoids w C)
    (first : Triple P A (fun rho ↦ ClassicalOnWires dim ws rho ∧
      ∀ m : Fin (2 ^ ws.length), pre m (branch dim ws m.val rho)))
    (next : ∀ m : Fin (2 ^ ws.length), Triple (pre m) C
      (fun rho ↦ ClassicalOnWires dim vs rho ∧
        ∀ n : Fin (2 ^ vs.length), post m n (branch dim vs n.val rho))) :
    Triple P (.useq A C) (fun rho ↦ ClassicalOnWires dim (ws ++ vs) rho ∧
      ∀ k : Fin (2 ^ (ws ++ vs).length),
        post ⟨k.val % 2 ^ ws.length, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
          ⟨k.val / 2 ^ ws.length, high_reading_lt ws vs k⟩
          (branch dim (ws ++ vs) k.val rho)) := by
  intro rho hp
  obtain ⟨hold, hpre⟩ := first rho hp
  have hnew (m : Fin (2 ^ ws.length)) := next m _ (hpre m)
  have hsum : c_eval C (c_eval A rho) =
      ∑ m : Fin (2 ^ ws.length), c_eval C (branch dim ws m.val (c_eval A rho)) := by
    calc
      _ = c_eval C (∑ m : Fin (2 ^ ws.length),
          branch dim ws m.val (c_eval A rho)) := congrArg (c_eval C) hold
      _ = _ := by rw [c_eval_finset_sum]
  have hcnew : ClassicalOnWires dim vs (c_eval C (c_eval A rho)) := by
    rw [hsum]
    exact classical_sum dim vs _ (fun m ↦ (hnew m).1)
  rw [c_eval_useq]
  refine ⟨classical_append dim ws vs hw hv _ (classical_channel C ws ha _ hold) hcnew, ?_⟩
  intro k
  have hs := (hnew ⟨k.val % 2 ^ ws.length, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).2
    ⟨k.val / 2 ^ ws.length, high_reading_lt ws vs k⟩
  dsimp only at hs
  unfold branch at hs ⊢
  rw [channel_band C ws ha] at hs
  rw [band_reading_mod] at hs
  rw [select_append dim ws vs k.val hw hv]
  exact hs

#verify_clean branch_eq_selectedRecord
#verify_clean classical_sum
#verify_clean high_reading_lt
#verify_clean conditional_sequence

end FormalRV.QParamSpec.Hoare.RecordPackedSequence
