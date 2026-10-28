import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpScalars
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Contracts.HoareArithmeticReference

/-!
# Cain–Xu arithmetic-reference admission from the top row

This module derives the admission conditions of the arithmetic reference from the parsed Cain–Xu top row.
`windows_of_top` shows that the rounded source windows cover every logical bit and stay inside the padded
register, and `fit_of_top` that the decoded lookup's `2^(wExp + wMul + 1) - 1` flag and copy wires fit in
the band of the adder's ancillas (`fitField`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareArithmeticAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare Matrix
open ProgramProof (cxDefs cxTopReq)
open HoareModExpInput HoareModExpIQFT HoareArithmeticReference HoarePreparationModExp

private def windows : SExpr := .app "ceilDiv"
  [.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "pieceLen"), .var "wMul"]
private def width : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
private def fields : SProp' :=
  ([.cmp .lt (.lit 0) (.var "gSep"), .cmp .lt (.lit 0) (.var "wMul"),
    .cmp .eq (.var "gSep") (.var "bits"), .cmp .eq (.var "pieceLen") (.var "bits"),
    .cmp .eq (.var "numWinMul") windows,
    .cmp .le (.mul (.var "numWinMul") (.var "wMul")) width] : List SProp').foldr .and .tt

/-- Rounded source windows cover every logical bit and stay inside the padded register. -/
theorem windows_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    v "bits" ≤ v "numWinMul" * v "wMul" ∧
      v "numWinMul" * v "wMul" ≤ registerWidth v := by
  have hf : SProp'.holds cxDefs (F + 5) c fields := by
    unfold cxTopReq at htop
    simp only [fields, windows, width, List.foldr, SProp'.holds] at htop ⊢
    tauto
  have hg : 0 < v "gSep" := lt_of_holds _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "gSep")) hf.1
  have hw : 0 < v "wMul" := lt_of_holds _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "wMul")) hf.2.1
  have ww := HoareModExpScalars.window_value F c v hv hg hw
  change SExpr.evalF cxDefs (F + 5) c windows = _ at ww
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have wr := ResourceProof.regWidth_value_at (F + 2) c _ _ _ _ _ _
    (vv _ "bits") (vv _ "gSep") (vv _ "pieceLen") (by omega)
  change SExpr.evalF cxDefs (F + 5) c width = _ at wr
  simp only [fields, List.foldr, SProp'.holds, CmpOp.rel, ww, wr,
    evalF_var_any, evalF_mul_any, evalF_lit_any, hv, ← Nat.cast_mul, toI_natCast] at hf
  norm_cast at hf
  rcases hf with ⟨_, _, hgb, hpb, hcount, hfit, _⟩
  have hpc : (v "bits" + v "gSep" - 1) / v "gSep" = 1 := by
    rw [hgb]
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hpc, Nat.one_mul, hpb] at hcount
  have hmod := Nat.mod_lt (v "bits" + v "wMul" - 1) hw
  have hdiv := Nat.mod_add_div (v "bits" + v "wMul" - 1) (v "wMul")
  rw [← hcount, Nat.mul_comm (v "wMul")] at hdiv
  exact ⟨by omega, hfit⟩

private def fitField : SProp' :=
  .cmp .le (.sub (.pow (.lit 2) (.add (.add (.var "wExp") (.var "wMul")) (.lit 1))) (.lit 1)) width

/-- The decoded lookup's flag and copy wires, `2^(wExp + wMul + 1) - 1` of them, fit the padded
register's width: they lie in the band of the adder's ancillas. -/
theorem fit_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    2 ^ (v "wExp" + v "wMul" + 1) - 1 ≤ registerWidth v := by
  have hf : SProp'.holds cxDefs (F + 5) c (.and (.cmp .lt (.lit 0) (.var "gSep")) fitField) := by
    unfold cxTopReq at htop
    simp only [fitField, width, SProp'.holds] at htop ⊢
    tauto
  have hg : 0 < v "gSep" := lt_of_holds _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "gSep")) hf.1
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have wr := ResourceProof.regWidth_value_at (F + 2) c _ _ _ _ _ _
    (vv _ "bits") (vv _ "gSep") (vv _ "pieceLen") (by omega)
  change SExpr.evalF cxDefs (F + 5) c width = _ at wr
  exact le_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ "wExp") (vv _ "wMul")) (evalF_lit_any _ _ _ _)))
    (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) wr hf.2

#verify_clean windows_of_top
#verify_clean fit_of_top
end FormalRV.Audit.CainXu2026.HoareArithmeticAdmission
