import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackPrepared
import FormalRV.QParamSpec.Hoare.Record.RecordRelativePlacement

/-!
# Add-back conditional clause and its record endpoints

This module ties the proposed add-back clause to the actual persistent record: its relative
endpoints (`lo`, `hi`) denote that record only at the declared record base (`endpoints`), the
declaration width is tied to the parsed add-back source (`declarationWidth`, `source_width`,
`width_value`), and `conditionalPost_iff` reads the clause `condition`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackCondition

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open HoareModAddBackPlacement (Layout)
open ResourceProof (gDefs)

def declarationWidth : SExpr := .mul (.lit 3) (.add (.var "bits") (.lit 2))
def lo : SExpr := .sub (.add (.var "cb") (.var "rOff")) declarationWidth
def hi : SExpr := .sub (.add (.add (.var "cb") (.var "rOff")) (.lit 1)) declarationWidth
def condition : Band × SExpr := (.range .c lo hi, .var "m")

theorem source_width : HoareModAddBackSource.row.qWidth = some declarationWidth := rfl

theorem width_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    SExpr.evalF gDefs F c declarationWidth = ((3 * (v "bits" + 2) : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "bits")) (evalF_lit_any _ _ _ _))

theorem endpoints (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) :
    c.recBase ≤ v "cb" + v "rOff" ∧
      toN (SExpr.evalF gDefs F c lo) = v "cb" + v "rOff" - c.recBase ∧
      toN (SExpr.evalF gDefs F c hi) = v "cb" + v "rOff" + 1 - c.recBase := by
  have hd := h.records_after
  have va (n : String) := valN_var gDefs F c n (v n) (hv n)
  have vs := evalF_add_nat gDefs F c (.var "cb") (.var "rOff") _ _ (va "cb") (va "rOff")
  rw [hr]
  refine ⟨by omega, ?_, ?_⟩
  · exact valN_toN (valN_sub _ _ _ _ _ _ _ vs (width_value F c v hv) (by omega))
  · exact valN_toN (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ vs (evalF_lit_any _ _ _ _)) (width_value F c v hv) (by omega))

theorem conditionalPost_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) (m : Fin (2 ^ 1)) (hm : m.val = v "m")
    (post : Option Assertion) (rho : DensityMat (v "dim")) :
    ConditionalPost gDefs F c (v "dim") condition post rho ↔
      ExactAssertion post ∧ RecordPartition.ClassicalOn (v "dim") (v "cb" + v "rOff") 1 rho ∧
        StateAssertionHolds gDefs F c (v "dim") post
          (RecordPartition.branch (v "dim") (v "cb" + v "rOff") 1 m rho) := by
  obtain ⟨hb, hlo, hhi⟩ := endpoints F c v hv h hr
  exact RecordPlacement.relative_conditionalPost gDefs F c (v "dim") lo hi (.var "m")
    (v "cb" + v "rOff") 1 hb hlo hhi m
    (by rw [valN_toN (valN_var _ _ _ _ _ (hv "m")), hm]) post rho

#verify_clean source_width
#verify_clean width_value
#verify_clean endpoints
#verify_clean conditionalPost_iff

end FormalRV.Audit.Gidney2025.HoareModAddBackCondition
