import FormalRV.QParamSpec.Hoare.Record.RecordPlacement
import FormalRV.QParamSpec.Hoare.Semantic

/-!
# State predicate for conditional ensures clauses

This module defines the state predicate needed by an authored conditional ensures clause:
`ClassicalOnWires`, `selectedRecord` and `ConditionalPost`, with the range lemmas
`classicalOnWires_stride`, `selectedRecord_range` and `conditionalPost_range`. It reuses the parsed
band's placement, the band projector and the shared state-assertion meaning, and checks classical
reconstruction as well as the selected subnormalized branch. Parser and `SpecBlock` integration are
separate; this module alone does not make a source contract conditional.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open scoped BigOperators Classical
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (strideWires)

/-- Classical reconstruction for exactly the physical wires selected by a parsed band. -/
noncomputable def ClassicalOnWires (dim : Nat) (ws : List Nat) (rho : DensityMat dim) : Prop :=
  rho = ∑ m : Fin (2 ^ ws.length),
    let P := bandProj dim ws (Nat.testBit m.val)
    P * rho * Pᴴ

/-- Select a source condition without normalizing its branch or moving its record base. -/
noncomputable def selectedRecord (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (condition : Band × SExpr) (rho : DensityMat dim) : DensityMat dim :=
  let P := bandProj dim (condition.1.wires de fuel c)
    (Nat.testBit (toN (SExpr.evalF de fuel c condition.2)))
  P * rho * Pᴴ

/-- Exact conditional postconditions retain classical conjuncts on the selected branch.
Approximate conditional assertions require their own meaning and are not admitted here. -/
noncomputable def ConditionalPost (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (condition : Band × SExpr) (post : Option Assertion) : Predicate dim := fun rho ↦
  ExactAssertion post ∧ ClassicalOnWires dim (condition.1.wires de fuel c) rho ∧
    StateAssertionHolds de fuel c dim post (selectedRecord de fuel c dim condition rho)

/-- Every density matrix is classical on no wires. -/
theorem classicalOnWires_nil (dim : Nat) (rho : DensityMat dim) : ClassicalOnWires dim [] rho := by
  simp [ClassicalOnWires, bandProj]

theorem classicalOnWires_stride (dim base width : Nat) (rho : DensityMat dim) :
    ClassicalOnWires dim (strideWires base 1 width) rho ↔
      RecordPartition.ClassicalOn dim base width rho := by
  have hlen : (strideWires base 1 width).length = width := by simp [strideWires]
  unfold ClassicalOnWires
  rw [hlen]
  rfl

theorem selectedRecord_range (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (lo hi value : SExpr) (a width : Nat)
    (ha : toN (SExpr.evalF de fuel c lo) = a)
    (hb : toN (SExpr.evalF de fuel c hi) = a + width) (m : Fin (2 ^ width))
    (hm : toN (SExpr.evalF de fuel c value) = m.val) (rho : DensityMat dim) :
    selectedRecord de fuel c dim (.range .c lo hi, value) rho =
      RecordPartition.branch dim (c.recBase + a) width m rho := by
  simp only [selectedRecord, RecordPlacement.range_record_wires de fuel c lo hi a
    (a + width) ha hb, Nat.add_sub_cancel_left, hm]
  rfl

/-- The branch adapter keeps the exact source record placement and assertion predicate. -/
theorem conditionalPost_range (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (lo hi value : SExpr) (a width : Nat)
    (ha : toN (SExpr.evalF de fuel c lo) = a)
    (hb : toN (SExpr.evalF de fuel c hi) = a + width) (m : Fin (2 ^ width))
    (hm : toN (SExpr.evalF de fuel c value) = m.val)
    (post : Option Assertion) (rho : DensityMat dim) :
    ConditionalPost de fuel c dim (.range .c lo hi, value) post rho ↔
      ExactAssertion post ∧ RecordPartition.ClassicalOn dim (c.recBase + a) width rho ∧
        StateAssertionHolds de fuel c dim post
          (RecordPartition.branch dim (c.recBase + a) width m rho) := by
  rw [ConditionalPost, selectedRecord_range de fuel c dim lo hi value a width ha hb m hm]
  simp only [RecordPlacement.range_record_wires de fuel c lo hi a (a + width) ha hb,
    Nat.add_sub_cancel_left, classicalOnWires_stride]

#verify_clean classicalOnWires_nil
#verify_clean classicalOnWires_stride
#verify_clean selectedRecord_range
#verify_clean conditionalPost_range

end FormalRV.QParamSpec.Hoare
