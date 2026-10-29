import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Geometry
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Family
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackCondition

/-!
# Conditional band of the A2 candidate

This module shows that the candidate's conditional band `condition`, the classical range from
`rslot - top` to `rslot + 1 - top` read as `m`, denotes its actual persistent record (`source_fields`,
`endpoints`, `conditionalPost_iff`). The additional source guard prevents relative record endpoints from
underflowing (`top_le`); `layout_of_requires` reads the step layout from the row's `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Condition

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (row)
open ResourceProof (gDefs)

def lo : SExpr := .sub (.var "rslot") (.var "top")
def hi : SExpr := .sub (.add (.var "rslot") (.lit 1)) (.var "top")
def condition : Band × SExpr := (.range .c lo hi, .var "m")

theorem source_fields : row.given = some condition ∧ row.qWidth = some (.var "top") ∧
    row.outcomes = Outcomes.none ∧ row.binders = [("m", some (.lit 2)), ("α", none)] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem layout_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) : StepLayout v := by
  apply HoareLoop3LookupContract.step_layout F c v hv
  unfold row HoareLoop3RecordGuard.stepRow at *
  simp only [SProp'.holds] at *
  tauto

theorem top_le (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires) : v "top" ≤ v "rslot" := by
  apply le_of_holds gDefs F c (.var "top") (.var "rslot")
    (v "top") (v "rslot") (valN_var _ _ _ _ _ (hv "top"))
    (valN_var _ _ _ _ _ (hv "rslot"))
  unfold row at hreq
  simp only [SProp'.holds] at *
  tauto

theorem endpoints (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (ht : v "top" ≤ v "rslot") (hr : c.recBase = v "top") :
    c.recBase ≤ v "rslot" ∧
      toN (SExpr.evalF gDefs F c lo) = v "rslot" - c.recBase ∧
      toN (SExpr.evalF gDefs F c hi) = v "rslot" + 1 - c.recBase := by
  have va (n : String) := valN_var gDefs F c n (v n) (hv n)
  rw [hr]
  refine ⟨ht, ?_, ?_⟩
  · exact valN_toN (valN_sub _ _ _ _ _ _ _ (va "rslot") (va "top") ht)
  · exact valN_toN (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (va "rslot") (evalF_lit_any _ _ _ _)) (va "top") (by omega))

theorem conditionalPost_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hreq : SProp'.holds gDefs F c row.requires)
    (hr : c.recBase = v "top") (m : Fin (2 ^ 1)) (hm : m.val = v "m")
    (post : Option Assertion) (rho : DensityMat (v "dim")) :
    ConditionalPost gDefs F c (v "dim") condition post rho ↔
      ExactAssertion post ∧ RecordPartition.ClassicalOn (v "dim") (v "rslot") 1 rho ∧
        StateAssertionHolds gDefs F c (v "dim") post
          (RecordPartition.branch (v "dim") (v "rslot") 1 m rho) := by
  obtain ⟨hb, hlo, hhi⟩ := endpoints F c v hv (top_le F c v hv hreq) hr
  exact RecordPlacement.relative_conditionalPost gDefs F c (v "dim") lo hi (.var "m")
    (v "rslot") 1 hb hlo hhi m
    (by rw [valN_toN (valN_var _ _ _ _ _ (hv "m")), hm]) post rho

#verify_clean source_fields
#verify_clean layout_of_requires
#verify_clean top_le
#verify_clean endpoints
#verify_clean conditionalPost_iff

end FormalRV.Audit.Gidney2025.HoareLoop3A2Condition
