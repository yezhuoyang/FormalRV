import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.RenameCongr
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFT
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue

/-!
# Cain–Xu preparation admission from the top row

This module derives the preparation admission facts from the caller's parsed Cain–Xu row. `source_fields`
reads the preparation fields from the source, with the register width `registerWidth`, and
`conditions_of_top` gives the existing numeric preparation interface with no extra geometric hypotheses.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoarePreparationRequires
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ProgramProof
open FormalRV.Audit.GidneyEkera2021.HoarePreparationRequires (Conditions)

def registerWidth : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]

private def fields : SProp' :=
  ([.cmp .lt (.lit 0) (.var "cm"), .cmp .le (.var "cm") (.var "bits"),
    .cmp .le (.mul (.var "N") (.pow (.lit 2) (.var "cm"))) (.pow (.lit 2) (.var "bits")),
    .cmp .lt (.var "N") (.pow (.lit 2) (.var "bits")),
    .cmp .eq (.mod (.mul (.var "N") (.var "Ninv")) (.pow (.lit 2) (.var "bits"))) (.lit 1),
    .cmp .lt (.var "Ninv") (.pow (.lit 2) (.var "bits")),
    .cmp .lt (.lit 1) (.var "g"), .cmp .lt (.var "g") (.var "N"),
    .cmp .eq (.var "gSep") (.var "bits"), .cmp .eq (.var "pieceLen") (.var "bits"),
    .cmp .le (.add (.var "pBase") registerWidth) (.var "wBase"),
    .cmp .le (.add (.var "wBase") registerWidth) (.var "ancZone"),
    .cmp .le (.add (.var "ancZone") registerWidth) (.var "addrZone"),
    .cmp .le (.add (.var "addrZone") (.mul (.var "numWinMul")
      (.app "zoneStride" [.var "wExp", .var "wMul"]))) (.var "accBase"),
    .cmp .le (.add (.var "accBase") (.var "bits")) (.var "addBase"),
    .cmp .le (.add (.add (.var "addBase") (.var "bits")) (.lit 1)) (.var "expWire"),
    .cmp .le (.add (.var "expWire") (.mul (.var "numMults") (.var "wExp"))) (.var "recBase"),
    .cmp .le (.add (.var "recBase") (.mul (.var "numMults") (.var "wExp"))) (.var "ctrlWire"),
    .cmp .lt (.var "ctrlWire") (.var "dim"),
    .cmp .eq (.mod (.var "N") (.lit 2)) (.lit 1),
    .cmp .lt (.lit 0) (.var "numMults"), .cmp .lt (.lit 0) (.var "wExp")] : List SProp').foldr .and .tt

private theorem source_fields (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreq : SProp'.holds de fuel c cxTopReq.requires) : SProp'.holds de fuel c fields := by
  unfold cxTopReq at hreq
  simp only [fields, registerWidth, List.foldr, SProp'.holds] at hreq ⊢
  tauto

/-- The existing numeric preparation interface, with no extra geometric hypotheses. -/
theorem conditions_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hreq : SProp'.holds cxDefs (F + 3) c cxTopReq.requires) :
    Conditions (v "dim") (v "bits") (v "cm") (v "N") (v "Ninv") (v "pBase")
      (v "wBase") (v "accBase") (v "addBase") (v "expWire")
      (v "numMults" * v "wExp") (v "ctrlWire") ∧
      0 < v "cm" ∧ v "N" % 2 = 1 ∧ 0 < v "numMults" * v "wExp" := by
  have hf := source_fields cxDefs (F + 3) c hreq
  simp only [fields, List.foldr, SProp'.holds] at hf
  rcases hf with ⟨hcm0, hcm, hcap, hN, hinv, hNi, hg, hgN, hgap, hpiece,
    hPW, hWA, hAZ, hZA, hAD, hDE, hER, hRC, hC, hodd, hnm, hwe, _⟩
  have varValue (f : Nat) (s : String) : SExpr.evalF cxDefs f c (.var s) = (v s : ℂ) :=
    valN_var _ _ _ _ _ (hv s)
  have powValue (s : String) : SExpr.evalF cxDefs (F + 3) c (.pow (.lit 2) (.var s)) =
      ((2 ^ v s : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 (v s) (evalF_lit_any _ _ _ _) (varValue _ s)
  have hc0 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (varValue _ "cm") hcm0
  have hc := le_of_holds _ _ _ _ _ _ _ (varValue _ "cm") (varValue _ "bits") hcm
  have hgap' := eq_of_holds _ _ _ _ _ _ _ (varValue _ "gSep") (varValue _ "bits") hgap
  have hpiece' := eq_of_holds _ _ _ _ _ _ _ (varValue _ "pieceLen") (varValue _ "bits") hpiece
  have hb : 0 < v "bits" := by omega
  have hpieces : (v "bits" + v "bits" - 1) / v "bits" = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hwidth : SExpr.evalF cxDefs (F + 3) c registerWidth = ((2 * v "bits" + 1 : Nat) : ℂ) := by
    have h := ResourceProof.regWidth_value_at F c (.var "bits") (.var "gSep") (.var "pieceLen")
      (v "bits") (v "bits") (v "bits") (varValue _ "bits")
      (by rw [varValue, hgap']) (by rw [varValue, hpiece']) (by omega)
    simpa only [registerWidth, ResourceProof.regWidthN, ResourceProof.pieceCountN,
      hpieces, Nat.one_mul] using h
  have hg' := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (varValue _ "g") hg
  have hgN' := lt_of_holds _ _ _ _ _ _ _ (varValue _ "g") (varValue _ "N") hgN
  have hN' := lt_of_holds _ _ _ _ _ _ _ (varValue _ "N") (powValue "bits") hN
  have hNi' := lt_of_holds _ _ _ _ _ _ _ (varValue _ "Ninv") (powValue "bits") hNi
  have hinv' := eq_of_holds _ _ _ _ _ _ _
    (valN_mod _ _ _ _ _ (v "N" * v "Ninv") (2 ^ v "bits")
      (evalF_mul_nat _ _ _ _ _ _ _ (varValue _ "N") (varValue _ "Ninv"))
      (powValue "bits") (by positivity)) (evalF_lit_any _ _ _ _) hinv
  have hcap' := le_of_holds _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (varValue _ "N") (powValue "cm")) (powValue "bits") hcap
  have hPW' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "pBase") hwidth) (varValue _ "wBase") hPW
  have hWA' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "wBase") hwidth) (varValue _ "ancZone") hWA
  have hAZ' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "ancZone") hwidth) (varValue _ "addrZone") hAZ
  have hZA' : v "addrZone" ≤ v "accBase" := by
    have hz := HoareProof.iqft_zoneStride_nonneg (F + 3) (v "wExp") (v "wMul") c
      (hv "wExp") (hv "wMul")
    change toI (SExpr.evalF cxDefs (F + 3) c _) ≤ toI (SExpr.evalF cxDefs (F + 3) c _) at hZA
    simp only [evalF_add_any, evalF_mul_any, evalF_var_any, hv, toI_natCast] at hZA
    have hlo : (v "addrZone" : Int) ≤ toI ((v "addrZone" : ℂ) + (v "numWinMul" : ℂ) *
        SExpr.evalF cxDefs (F + 3) c (.app "zoneStride" [.var "wExp", .var "wMul"])) := by
      rw [← toI_natCast (v "addrZone")]
      apply Int.floor_mono
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hz)
    omega
  have hAD' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "accBase") (varValue _ "bits")) (varValue _ "addBase") hAD
  have hDE' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "addBase")
      (varValue _ "bits")) (evalF_lit_any _ _ _ _)) (varValue _ "expWire") hDE
  have hExp := evalF_mul_nat cxDefs (F + 3) c _ _ _ _ (varValue _ "numMults") (varValue _ "wExp")
  have hER' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "expWire") hExp) (varValue _ "recBase") hER
  have hRC' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (varValue _ "recBase") hExp) (varValue _ "ctrlWire") hRC
  have hC' := lt_of_holds _ _ _ _ _ _ _ (varValue _ "ctrlWire") (varValue _ "dim") hC
  have ho := eq_of_holds _ _ _ _ _ _ _ (valN_mod _ _ _ _ _ _ 2 (varValue _ "N")
    (evalF_lit_any _ _ _ _) (by omega)) (evalF_lit_any _ _ _ _) hodd
  have hm := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (varValue _ "numMults") hnm
  have hw := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (varValue _ "wExp") hwe
  exact ⟨⟨hc, by omega, hN', hinv', hNi', by omega, by omega, hAD', hDE', by omega,
    hC', hcap'⟩, hc0, ho, Nat.mul_pos hm hw⟩

#verify_clean conditions_of_top
end FormalRV.Audit.CainXu2026.HoarePreparationRequires
