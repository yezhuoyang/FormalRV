import FormalRV.QParamSpec.Hoare.Record.RecordAssertion
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# Joint selection of several record bands

This module gives the algebra for retaining several source-authored record bands, using the band
projectors and the `selectedRecord` meaning throughout. It proves that band projectors and
selections commute (`projectors_commute`, `sandwich_commute`, `selected_commute`), that selection
preserves classicality (`selected_preserves_classical`), and `joint_reconstruction`. No parser
extension or third-loop source contract is installed by these lemmas.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordJointSelection

open scoped BigOperators Classical
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisReadoutEvent (bandProj_eq_diagonal)

theorem projectors_commute (dim : Nat) (ws vs : List Nat) (a b : Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) (hv : ∀ w ∈ vs, w < dim) :
    Commute (bandProj dim ws a) (bandProj dim vs b) := by
  rw [bandProj_eq_diagonal dim ws a hw, bandProj_eq_diagonal dim vs b hv]
  exact Matrix.commute_diagonal _ _

theorem sandwich_commute {dim : Nat} (P Q : Square dim) (h : Commute P Q)
    (rho : DensityMat dim) :
    P * (Q * rho * Qᴴ) * Pᴴ = Q * (P * rho * Pᴴ) * Qᴴ := by
  calc
    _ = (P * Q) * rho * (P * Q)ᴴ := by simp only [conjTranspose_mul, mul_assoc]
    _ = (Q * P) * rho * (Q * P)ᴴ := by rw [h.eq]
    _ = _ := by simp only [conjTranspose_mul, mul_assoc]

theorem selected_commute (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (a b : Band × SExpr)
    (ha : ∀ w ∈ a.1.wires de fuel c, w < dim)
    (hb : ∀ w ∈ b.1.wires de fuel c, w < dim) (rho : DensityMat dim) :
    selectedRecord de fuel c dim a (selectedRecord de fuel c dim b rho) =
      selectedRecord de fuel c dim b (selectedRecord de fuel c dim a rho) := by
  exact sandwich_commute _ _ (projectors_commute dim _ _ _ _ ha hb) rho

theorem classicalOn_sandwich (dim : Nat) (ws : List Nat) (Q : Square dim)
    (hQ : ∀ m : Fin (2 ^ ws.length), Commute Q (bandProj dim ws (Nat.testBit m.val)))
    (rho : DensityMat dim) (hr : ClassicalOnWires dim ws rho) :
    ClassicalOnWires dim ws (Q * rho * Qᴴ) := by
  change Q * rho * Qᴴ = ∑ m : Fin (2 ^ ws.length),
    bandProj dim ws (Nat.testBit m.val) * (Q * rho * Qᴴ) *
      (bandProj dim ws (Nat.testBit m.val))ᴴ
  calc
    _ = Q * (∑ m : Fin (2 ^ ws.length),
        bandProj dim ws (Nat.testBit m.val) * rho *
          (bandProj dim ws (Nat.testBit m.val))ᴴ) * Qᴴ := congrArg (fun r ↦ Q * r * Qᴴ) hr
    _ = ∑ m : Fin (2 ^ ws.length), Q *
        (bandProj dim ws (Nat.testBit m.val) * rho *
          (bandProj dim ws (Nat.testBit m.val))ᴴ) * Qᴴ := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl (fun m _ ↦ sandwich_commute _ _ (hQ m) rho)

theorem selected_preserves_classical (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ws : List Nat) (a : Band × SExpr)
    (hw : ∀ w ∈ ws, w < dim) (ha : ∀ w ∈ a.1.wires de fuel c, w < dim)
    (rho : DensityMat dim) (hr : ClassicalOnWires dim ws rho) :
    ClassicalOnWires dim ws (selectedRecord de fuel c dim a rho) :=
  classicalOn_sandwich dim ws _ (fun _ ↦ projectors_commute dim _ _ _ _ ha hw) rho hr

theorem joint_reconstruction (dim : Nat) (ws vs : List Nat)
    (hw : ∀ w ∈ ws, w < dim) (hv : ∀ w ∈ vs, w < dim)
    (rho : DensityMat dim) (hws : ClassicalOnWires dim ws rho)
    (hvs : ClassicalOnWires dim vs rho) :
    rho = ∑ m : Fin (2 ^ ws.length), ∑ n : Fin (2 ^ vs.length),
      bandProj dim vs (Nat.testBit n.val) *
        (bandProj dim ws (Nat.testBit m.val) * rho *
          (bandProj dim ws (Nat.testBit m.val))ᴴ) *
        (bandProj dim vs (Nat.testBit n.val))ᴴ := by
  calc
    _ = ∑ m : Fin (2 ^ ws.length), bandProj dim ws (Nat.testBit m.val) * rho *
        (bandProj dim ws (Nat.testBit m.val))ᴴ := hws
    _ = _ := by
      refine Finset.sum_congr rfl (fun m _ ↦ ?_)
      exact classicalOn_sandwich dim vs _
        (fun n ↦ projectors_commute dim ws vs _ _ hw hv) rho hvs

#verify_clean projectors_commute
#verify_clean sandwich_commute
#verify_clean selected_commute
#verify_clean classicalOn_sandwich
#verify_clean selected_preserves_classical
#verify_clean joint_reconstruction

end FormalRV.QParamSpec.Hoare.RecordJointSelection
