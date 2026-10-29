import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTRequires
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.HoareArithmeticRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareSuccessRequires

/-!
# Cain–Xu IQFT call admission

This module completes the admission of the actual Cain–Xu IQFT call, including its auxiliary workspace
guard. `stride_value` evaluates the zone stride, `extraFields` and `extraConditions` state the extra guard
over the register width `widthExpr` and zone `zoneExpr`, and `extra_conditions_of_top` derives it from the
top row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareIQFTAdmission
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open SemanticProof HoareLayout HoareProof
open ResourceProof (zoneStrideN)

theorem stride_value (F : Nat) (c : Ctx) (we wm : Nat)
    (he : c.lookupVar "wExp" = (we : ℂ)) (hm : c.lookupVar "wMul" = (wm : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (.app "zoneStride" [.var "wExp", .var "wMul"]) =
      (zoneStrideN we wm : ℂ) := by
  change SExpr.evalF ProgramProof.cxDefs (F + 3) c _ = _
  rw [ResourceProof.evalF_app2_unfold "zoneStride" "wExp" "wMul" _ iqft_zoneStride_lookup
    (F + 2) c (.var "wExp") (.var "wMul"), evalF_var_any, evalF_var_any, he, hm]
  let cc : Ctx := { c with vars := ("wExp", (we : ℂ)) :: ("wMul", (wm : ℂ)) :: c.vars }
  have hw : cc.lookupVar "wExp" = (we : ℂ) := by simp [cc, Ctx.lookupVar]
  have hm' : cc.lookupVar "wMul" = (wm : ℂ) := by simp [cc, Ctx.lookupVar]
  have hs (f : Nat) : SExpr.evalF cxDefs f cc (.add (.var "wExp") (.var "wMul")) = ((we + wm : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ we wm (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hm')
  have lo := ResourceProof.halfLo_value_at (F + 1) cc _ (we + wm) (hs (F + 1))
  have hi := ResourceProof.halfHi_value_at (F + 1) cc _ (we + wm) (hs (F + 1))
  change SExpr.evalF cxDefs (F + 2) cc GEFullStatePilot.zsBody = _
  exact evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hs (F + 2)))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) lo))
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hi)

def widthExpr : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
def zoneExpr : SExpr := .app "zoneStride" [.var "wExp", .var "wMul"]
def extraFields (anc : String) : SProp' :=
  ([.cmp .lt (.lit 0) (.var "numMults"), .cmp .lt (.lit 0) (.var "numWinMul"),
    .cmp .lt (.lit 0) (.var "gSep"), .cmp .lt (.lit 2) (.var "pieceLen"),
    .cmp .le (.var "gSep") (.var "pieceLen"),
    .cmp .le (.add (.var anc) widthExpr) (.var "addrZone"),
    .cmp .le (.add (.var "addrZone") (.mul (.var "numWinMul") zoneExpr))
      (.var "expWire")] : List SProp').foldr .and .tt

def extraConditions (v : String → Nat) (anc : Nat) : Prop :=
  0 < v "numMults" ∧ 0 < v "numWinMul" ∧ 0 < v "gSep" ∧ 2 < v "pieceLen" ∧
    v "gSep" ≤ v "pieceLen" ∧
    anc + ResourceProof.regWidthN (v "bits") (v "gSep") (v "pieceLen") ≤ v "addrZone" ∧
    v "addrZone" + v "numWinMul" * zoneStrideN (v "wExp") (v "wMul") ≤ v "expWire"

theorem extra_conditions_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 3) c topSpec.requires) : extraConditions v (v "ancZone") := by
  have fields : SProp'.holds cxDefs (F + 3) c (extraFields "ancZone") := by
    unfold topSpec at htop
    simp only [extraFields, widthExpr, zoneExpr, List.foldr, SProp'.holds] at htop ⊢
    have harith : toI (SExpr.evalF cxDefs (F + 3) c (.var "accBase")) ≤
        toI (SExpr.evalF cxDefs (F + 3) c (.var "expWire")) := by
      simp only [evalF_add_any, evalF_var_any, evalF_lit_any, hv, ← Nat.cast_add, toI_natCast] at htop ⊢
      omega
    have hind : toI (SExpr.evalF cxDefs (F + 3) c
        (.add (.var "addrZone") (.mul (.var "numWinMul") zoneExpr))) ≤
        toI (SExpr.evalF cxDefs (F + 3) c (.var "accBase")) := by tauto
    exact ⟨by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, hind.trans harith, trivial⟩
  have hg : 0 < v "gSep" := by
    have hh := fields
    simp only [extraFields, List.foldr, SProp'.holds] at hh
    exact lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "gSep")) hh.2.2.1
  have hw := ResourceProof.regWidth_value_at F c (.var "bits") (.var "gSep") (.var "pieceLen")
    (v "bits") (v "gSep") (v "pieceLen")
    (valN_var _ _ _ _ _ (hv "bits")) (valN_var _ _ _ _ _ (hv "gSep"))
    (valN_var _ _ _ _ _ (hv "pieceLen")) (by omega)
  change SExpr.evalF cxDefs (F + 3) c
    (.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]) = _ at hw
  have hz := stride_value F c _ _ (hv "wExp") (hv "wMul")
  simp only [extraFields, widthExpr, zoneExpr, List.foldr, SProp'.holds, CmpOp.rel,
    evalF_add_any, evalF_mul_any, hw, hz, evalF_var_any, evalF_lit_any, hv,
    ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at fields
  norm_cast at fields
  exact ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2.1,
    fields.2.2.2.2.2.1, fields.2.2.2.2.2.2.1⟩

#verify_clean stride_value
#verify_clean extra_conditions_of_top
end FormalRV.Audit.CainXu2026.HoareIQFTAdmission
