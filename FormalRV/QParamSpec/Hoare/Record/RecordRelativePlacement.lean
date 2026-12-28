import FormalRV.QParamSpec.Hoare.Record.RecordAssertion

/-!
# Relative source bands for absolute gadget records

This module shows that an explicitly relative source band can denote an absolute gadget record band.
Its endpoints subtract the declared record base, and the lower endpoint must be at or above that
base (`relative_range_wires`, `relative_selected`, `relative_conditionalPost`). This bridge neither
changes the meaning of classical bands nor identifies distinct contexts.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPlacement

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (strideWires)

theorem relative_range_wires (de : DefEnv) (fuel : Nat) (c : Ctx)
    (lo hi : SExpr) (base width : Nat) (hbase : c.recBase ≤ base)
    (hlo : toN (SExpr.evalF de fuel c lo) = base - c.recBase)
    (hhi : toN (SExpr.evalF de fuel c hi) = base + width - c.recBase) :
    Band.wires de fuel c (.range .c lo hi) = strideWires base 1 width := by
  rw [range_record_wires de fuel c lo hi _ _ hlo hhi]
  congr 1 <;> omega

theorem relative_selected (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (lo hi value : SExpr) (base width : Nat) (hbase : c.recBase ≤ base)
    (hlo : toN (SExpr.evalF de fuel c lo) = base - c.recBase)
    (hhi : toN (SExpr.evalF de fuel c hi) = base + width - c.recBase)
    (m : Fin (2 ^ width)) (hm : toN (SExpr.evalF de fuel c value) = m.val)
    (rho : DensityMat dim) :
    selectedRecord de fuel c dim (.range .c lo hi, value) rho =
      RecordPartition.branch dim base width m rho := by
  simp only [selectedRecord, relative_range_wires de fuel c lo hi base width hbase hlo hhi,
    hm, RecordPartition.branch, RecordPartition.projector]

theorem relative_conditionalPost (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (lo hi value : SExpr) (base width : Nat) (hbase : c.recBase ≤ base)
    (hlo : toN (SExpr.evalF de fuel c lo) = base - c.recBase)
    (hhi : toN (SExpr.evalF de fuel c hi) = base + width - c.recBase)
    (m : Fin (2 ^ width)) (hm : toN (SExpr.evalF de fuel c value) = m.val)
    (post : Option Assertion) (rho : DensityMat dim) :
    ConditionalPost de fuel c dim (.range .c lo hi, value) post rho ↔
      ExactAssertion post ∧ RecordPartition.ClassicalOn dim base width rho ∧
        StateAssertionHolds de fuel c dim post (RecordPartition.branch dim base width m rho) := by
  rw [ConditionalPost, relative_selected de fuel c dim lo hi value base width hbase hlo hhi m hm]
  simp only [relative_range_wires de fuel c lo hi base width hbase hlo hhi,
    classicalOnWires_stride]

#verify_clean relative_range_wires
#verify_clean relative_selected
#verify_clean relative_conditionalPost

end FormalRV.QParamSpec.Hoare.RecordPlacement
