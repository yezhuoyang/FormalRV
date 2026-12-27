import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInput

/-!
# Cain–Xu modexp input layout from the top guard

This module derives the layout of the modexp input tensor from the parsed Cain–Xu top guard. `TopGeometry`
is the numeric layout of the top row, shared by arithmetic and terminal admission, read through the source
expressions `rwExpr`, `zsExpr`, `rcExpr` and `ewExpr`; `topGeometry_of_top` and `geometry_of_top` derive it
and the input `Geometry` from the top row. The records hold the modexp's, the `nA + ehL` exponent bits' and
the readout's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareModExpInputLayout
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareModExpInput HoareModExpIQFT
open ProgramProof (cxDefs cxTopReq)

private def rwExpr : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
private def zsExpr : SExpr := .app "zoneStride" [.var "wExp", .var "wMul"]
private def rcExpr : SExpr := .app "measLaChain"
  [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]
private def ewExpr : SExpr := .mul (.var "numMults") (.var "wExp")
private def fields : SProp' :=
  ([.cmp .lt (.lit 0) (.var "cm"), .cmp .le (.var "cm") (.var "bits"),
    .cmp .eq (.var "gSep") (.var "bits"), .cmp .eq (.var "pieceLen") (.var "bits"),
    .cmp .le (.add (.var "pBase") rwExpr) (.var "wBase"),
    .cmp .le (.add (.var "wBase") rwExpr) (.var "ancZone"),
    .cmp .le (.add (.var "ancZone") rwExpr) (.var "addrZone"),
    .cmp .le (.add (.var "addrZone") (.mul (.var "numWinMul") zsExpr)) (.var "accBase"),
    .cmp .le (.add (.var "accBase") (.var "bits")) (.var "addBase"),
    .cmp .le (.add (.add (.var "addBase") (.var "bits")) (.lit 1)) (.var "expWire"),
    .cmp .le (.add (.var "expWire") ewExpr) (.var "recBase"),
    .cmp .le (.add (.var "recBase") ewExpr) (.var "ctrlWire"),
    .cmp .eq (.var "recSlots")
      (.add (.add (.add rcExpr (.var "nA")) (.var "ehL")) rwExpr),
    .cmp .le (.add (.add (.var "ctrlWire") (.lit 1)) (.var "recSlots")) (.var "dim")] :
      List SProp').foldr .and .tt

/-- Numeric layout of the actual top row, shared by arithmetic and terminal admission. -/
structure TopGeometry (v : String → Nat) : Prop where
  cm_positive : 0 < v "cm"
  padding : v "cm" ≤ v "bits"
  gap : v "gSep" = v "bits"
  piece : v "pieceLen" = v "bits"
  data_work : v "pBase" + registerWidth v ≤ v "wBase"
  work_ancilla : v "wBase" + registerWidth v ≤ v "ancZone"
  ancilla_zone : v "ancZone" + registerWidth v ≤ v "addrZone"
  zone_scratch : v "addrZone" + v "numWinMul" *
    ResourceProof.zoneStrideN (v "wExp") (v "wMul") ≤ v "accBase"
  scratch_order : v "accBase" + v "bits" ≤ v "addBase"
  scratch_exponent : v "addBase" + v "bits" + 1 ≤ v "expWire"
  exponent_copy : v "expWire" + v "numMults" * v "wExp" ≤ v "recBase"
  copy_control : v "recBase" + v "numMults" * v "wExp" ≤ v "ctrlWire"
  record_slots : v "recSlots" = ResourceProof.measLaChainN
    (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul") +
      v "nA" + v "ehL" + registerWidth v
  records_fit : v "ctrlWire" + 1 + v "recSlots" ≤ v "dim"
  width : registerWidth v = 2 * v "bits" + 1

theorem topGeometry_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) : TopGeometry v := by
  have hf : SProp'.holds cxDefs (F + 5) c fields := by
    unfold cxTopReq at htop
    simp only [fields, rwExpr, zsExpr, rcExpr, ewExpr, List.foldr, SProp'.holds] at htop ⊢
    tauto
  have hc : 0 < v "cm" :=
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cm")) hf.1
  have hcb : v "cm" ≤ v "bits" :=
    le_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cm"))
      (valN_var _ _ _ _ _ (hv "bits")) hf.2.1
  have hgb : v "gSep" = v "bits" :=
    eq_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "gSep"))
      (valN_var _ _ _ _ _ (hv "bits")) hf.2.2.1
  have hpb : v "pieceLen" = v "bits" :=
    eq_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "pieceLen"))
      (valN_var _ _ _ _ _ (hv "bits")) hf.2.2.2.1
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have wr := ResourceProof.regWidth_value_at (F + 2) c (.var "bits") (.var "gSep")
    (.var "pieceLen") _ _ _ (vv _ _) (vv _ _) (vv _ _) (by omega)
  have zs := HoareIQFTAdmission.stride_value (F + 2) c _ _ (hv "wExp") (hv "wMul")
  change SExpr.evalF cxDefs (F + 5) c
    (.app "zoneStride" [.var "wExp", .var "wMul"]) = _ at zs
  have rs := ResourceProof.measLaChain_value_at F c (.var "wExp") (.var "wMul")
    (.var "W") (.var "numMults") (.var "numWinMul") _ _ _ _ _
    (vv _ _) (vv _ _) (vv _ _) (vv _ _) (vv _ _)
  simp only [fields, rwExpr, zsExpr, rcExpr, ewExpr, List.foldr, SProp'.holds,
    CmpOp.rel, wr, zs, rs, evalF_add_any, evalF_mul_any, evalF_var_any,
    evalF_lit_any, hv, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hf
  norm_cast at hf
  have hdiv : (v "bits" + v "bits" - 1) / v "bits" = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hw : registerWidth v = 2 * v "bits" + 1 := by
    simp only [registerWidth, ResourceProof.regWidthN, ResourceProof.pieceCountN,
      hgb, hpb, hdiv, Nat.one_mul]
  rcases hf with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hw⟩

theorem geometry_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) : Geometry (modValues v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hw⟩ :=
    topGeometry_of_top F c v hv htop
  simp only [registerWidth] at *
  constructor <;>
    simp (disch := decide) only [modValues, registerWidth, zoneStop, recordStop,
      ite_eq_left, ite_eq_right] <;> omega

#verify_clean geometry_of_top
#verify_clean topGeometry_of_top
end FormalRV.Audit.CainXu2026.HoareModExpInputLayout
