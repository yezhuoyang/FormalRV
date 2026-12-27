import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpInputLayout
import FormalRV.Audit.CainXu2026.Semantic.ModExp.HoareModExpWriterAction

/-!
# Cain–Xu modexp scalar admission

This module discharges the scalar admission of the Cain–Xu modexp call from the top row. `scalarGuard` is
the first 26 conjuncts of the call's guard in the row's order, `Numeric` the implementation conditions
decoded from the gadget's own guard, and `scalar_guard_of_top` derives every scalar guard from the top row
at the renamed call. `tableGuard` projects the two remaining table clauses from the parsed row, and
`requires_of_parts` and `pre_of_top_tables` assemble the call's `requires` once the table clauses are
supplied; the table laws remain separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareModExpScalars
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ProgramProof (cxDefs cxTopReq)
open HoareModExpInput HoareModExpIQFT

private def pieces : SExpr := .app "pieceCount" [.var "bits", .var "gSep"]
private def width : SExpr := .app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]
private def zones : SExpr := .app "zoneStride" [.var "wExp", .var "wMul"]
private def records : SExpr := .app "measLaChain"
  [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]
private def windows : SExpr := .app "ceilDiv" [.mul pieces (.var "pieceLen"), .var "wMul"]

private def sharedFields (lg : String) : List SProp' :=
  [.cmp .lt (.lit 0) (.var "numMults"), .cmp .lt (.lit 0) (.var "numWinMul"),
   .cmp .lt (.lit 0) (.var "wExp"), .cmp .lt (.lit 0) (.var "wMul"),
   .cmp .eq (.var "numWinMul") windows,
   .cmp .le (.mul (.var "numWinMul") (.var "wMul")) width,
   .cmp .le (.sub (.pow (.lit 2) (.add (.add (.var "wExp") (.var "wMul")) (.lit 1))) (.lit 1)) width,
   .cmp .lt (.lit 0) (.var "gSep"), .cmp .lt (.lit 2) (.var "pieceLen"),
   .cmp .le (.var "gSep") (.var "pieceLen"),
   .cmp .le (.pow (.lit 2) (.var lg)) (.var "pieceLen"),
   .cmp .lt (.var "pieceLen") (.mul (.lit 2) (.pow (.lit 2) (.var lg))),
   .cmp .lt (.lit 0) (.var "W"), .cmp .le (.var "W") (.mul pieces (.var "gSep")),
   .cmp .eq (.var "gSep") (.var "bits"), .cmp .eq (.var "pieceLen") (.var "bits"),
   .cmp .eq (.var "tSize") (.pow (.lit 2) (.add (.var "wExp") (.var "wMul")))]

/-- The first 26 conjuncts, in the actual row's order. -/
def scalarGuard : SProp' :=
  ([.cmp .lt (.lit 0) (.var "numMults"), .cmp .lt (.lit 0) (.var "numWinMul"),
    .cmp .lt (.lit 0) (.var "wExp"), .cmp .lt (.lit 0) (.var "wMul"),
    .cmp .eq (.var "numWinMul") windows,
    .cmp .le (.mul (.var "numWinMul") (.var "wMul")) width,
    .cmp .le (.sub (.pow (.lit 2) (.add (.add (.var "wExp") (.var "wMul")) (.lit 1))) (.lit 1)) width,
    .cmp .le (.add (.var "pBase") width) (.var "wBase"),
    .cmp .le (.add (.var "wBase") width) (.var "anzBase"),
    .cmp .le (.add (.var "anzBase") width) (.var "addrZone"),
    .cmp .le (.add (.var "addrZone") (.mul (.var "numWinMul") zones)) (.var "eBase"),
    .cmp .le (.add (.var "eBase") (.mul (.var "numMults") (.var "wExp"))) (.var "ctrlIdx"),
    .cmp .lt (.var "ctrlIdx") (.var "dim"), .cmp .lt (.var "ctrlIdx") (.var "cb"),
    .cmp .le (.add (.var "cb") records) (.var "dim"),
    .cmp .lt (.lit 0) (.var "bits"), .cmp .lt (.lit 0) (.var "gSep"),
    .cmp .lt (.lit 2) (.var "pieceLen"), .cmp .le (.var "gSep") (.var "pieceLen"),
    .cmp .le (.pow (.lit 2) (.var "lg")) (.var "pieceLen"),
    .cmp .lt (.var "pieceLen") (.mul (.lit 2) (.pow (.lit 2) (.var "lg"))),
    .cmp .lt (.lit 0) (.var "W"), .cmp .le (.var "W") (.mul (.var "gSep") pieces),
    .cmp .eq (.var "gSep") (.var "bits"), .cmp .eq (.var "pieceLen") (.var "bits"),
    .cmp .eq (.var "tSize") (.pow (.lit 2) (.add (.var "wExp") (.var "wMul")))] :
      List SProp').foldr .and .tt

theorem window_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hg : 0 < v "gSep") (hw : 0 < v "wMul") :
    SExpr.evalF cxDefs (F + 5) c windows =
      ((((v "bits" + v "gSep" - 1) / v "gSep" * v "pieceLen" + v "wMul" - 1) /
        v "wMul" : Nat) : ℂ) := by
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have pc := ResourceProof.pieceCount_value_at (F + 2) c (.var "bits") (.var "gSep")
    _ _ (vv _ _) (vv _ _) (by omega)
  rw [windows, pieces, ResourceProof.evalF_app2_unfold "ceilDiv" "x" "y" _
    ResourceProof.ceilDiv_lookup (F + 4) c _ _,
    evalF_mul_nat _ _ _ _ _ _ _ pc (vv _ "pieceLen"), evalF_var_any, hv]
  let n := (v "bits" + v "gSep" - 1) / v "gSep" * v "pieceLen"
  let cc : Ctx := { c with vars := ("x", (n : ℂ)) :: ("y", (v "wMul" : ℂ)) :: c.vars }
  exact valN_fdiv cxDefs (F + 4) cc _ _ (n + v "wMul" - 1) (v "wMul")
    (valN_sub _ _ _ _ _ _ 1
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar])))
      (evalF_lit_any _ _ _ _) (by omega))
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar])) hw

/-- Implementation conditions decoded from the standalone gadget's own guard. -/
structure Numeric (v : String → Nat) : Prop where
  layout : HoareModExpWriterAction.Layout v
  width : 2 ≤ v "wExp" + v "wMul"
  bits : 2 < v "bits"
  log_lower : 2 ^ v "lg" ≤ v "bits"
  log_upper : v "bits" < 2 * 2 ^ v "lg"
  table_width : v "W" ≤ v "bits"
  gap : v "gSep" = v "bits"
  piece : v "pieceLen" = v "bits"

/-- All scalar guards follow from the top row, for every amplitude at the actual renamed call. -/
theorem scalar_guard_of_top (F : Nat) (c cc : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hcc : ∀ name, cc.lookupVar name = (modValues v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    SProp'.holds cxDefs (F + 5) cc scalarGuard := by
  have hf : SProp'.holds cxDefs (F + 5) c ((sharedFields "lgPiece").foldr .and .tt) := by
    unfold cxTopReq at htop
    simp only [sharedFields, width, windows, pieces, List.foldr, SProp'.holds] at htop ⊢
    tauto
  have hg : 0 < v "gSep" := by
    have hh : SProp'.holds cxDefs (F + 5) c (.cmp .lt (.lit 0) (.var "gSep")) := by
      simp only [sharedFields, List.foldr, SProp'.holds] at hf ⊢
      tauto
    exact lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "gSep")) hh
  have hw : 0 < v "wMul" :=
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "wMul")) hf.2.2.2.1
  have evals (cx : Ctx) (vx : String → Nat) (hx : ∀ name, cx.lookupVar name = (vx name : ℂ))
      (hgap : 0 < vx "gSep") (hwm : 0 < vx "wMul") :=
    window_value F cx vx hx hgap hwm
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have vc (f : Nat) (name : String) := valN_var cxDefs f cc name (modValues v name) (hcc name)
  have wr := ResourceProof.regWidth_value_at (F + 2) c _ _ _ _ _ _ (vv _ "bits") (vv _ "gSep") (vv _ "pieceLen") (by omega)
  have wc := ResourceProof.regWidth_value_at (F + 2) cc _ _ _ _ _ _ (vc _ "bits") (vc _ "gSep") (vc _ "pieceLen")
    (by change 1 ≤ v "bits" + v "gSep"; omega)
  have pc := ResourceProof.pieceCount_value_at (F + 3) c _ _ _ _ (vv _ "bits") (vv _ "gSep") (by omega)
  have qc := ResourceProof.pieceCount_value_at (F + 3) cc _ _ _ _ (vc _ "bits") (vc _ "gSep")
    (by change 1 ≤ v "bits" + v "gSep"; omega)
  have zc := HoareIQFTAdmission.stride_value (F + 2) cc _ _ (hcc "wExp") (hcc "wMul")
  change SExpr.evalF cxDefs (F + 5) cc (.app "zoneStride" [.var "wExp", .var "wMul"]) = _ at zc
  have rc := ResourceProof.measLaChain_value_at F cc _ _ _ _ _ _ _ _ _ _
    (vc _ "wExp") (vc _ "wMul") (vc _ "W") (vc _ "numMults") (vc _ "numWinMul")
  have ww := evals c v hv hg hw
  have wwc := evals cc (modValues v) hcc hg hw
  dsimp only [windows, pieces] at ww wwc
  have powV (cx : Ctx) (vx : String → Nat) (hx : ∀ name, cx.lookupVar name = (vx name : ℂ)) (s : String) :=
    valN_pow cxDefs (F + 5) cx (.lit 2) (.var s) 2 (vx s) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hx s))
  have pw := valN_pow cxDefs (F + 5) c (.lit 2) (.add (.var "wExp") (.var "wMul")) 2
    (v "wExp" + v "wMul") (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _ (vv _ "wExp") (vv _ "wMul"))
  have pwc := valN_pow cxDefs (F + 5) cc (.lit 2) (.add (.var "wExp") (.var "wMul")) 2
    (modValues v "wExp" + modValues v "wMul") (evalF_lit_any _ _ _ _) (evalF_add_nat _ _ _ _ _ _ _ (vc _ "wExp") (vc _ "wMul"))
  -- the decoded lookup's fit: `2^(wExp + wMul + 1) - 1`, at the top and at the call
  have fw := valN_sub cxDefs (F + 5) c _ (.lit 1) _ 1
    (valN_pow cxDefs (F + 5) c (.lit 2) (.add (.add (.var "wExp") (.var "wMul")) (.lit 1)) 2
      (v "wExp" + v "wMul" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "wExp") (vv _ "wMul"))
        (evalF_lit_any _ _ _ _)))
    (evalF_lit_any _ _ _ _) Nat.one_le_two_pow
  have fwc := valN_sub cxDefs (F + 5) cc _ (.lit 1) _ 1
    (valN_pow cxDefs (F + 5) cc (.lit 2) (.add (.add (.var "wExp") (.var "wMul")) (.lit 1)) 2
      (modValues v "wExp" + modValues v "wMul" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vc _ "wExp") (vc _ "wMul"))
        (evalF_lit_any _ _ _ _)))
    (evalF_lit_any _ _ _ _) Nat.one_le_two_pow
  have geometry := HoareModExpInputLayout.geometry_of_top F c v hv htop
  rcases geometry with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp only [sharedFields, List.foldr, SProp'.holds, CmpOp.rel, width, windows, pieces,
    wr, pc, ww, pw, fw, powV c v hv, evalF_add_any, evalF_mul_any, evalF_var_any, evalF_lit_any,
    hv, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hf
  norm_cast at hf
  simp only [scalarGuard, List.foldr, SProp'.holds, CmpOp.rel, width, windows, pieces, zones, records,
    wc, qc, wwc, zc, rc, pwc, fwc, powV cc (modValues v) hcc, evalF_add_any, evalF_mul_any,
    evalF_var_any, evalF_lit_any, hcc, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast]
  simp (disch := decide) only [modValues, registerWidth, zoneStop, recordStop,
    ite_eq_left, ite_eq_right] at *
  rw [Nat.mul_comm (v "gSep")]
  norm_cast
  repeat' constructor
  all_goals omega

private def dropConjuncts : Nat → SProp' → SProp'
  | 0, p => p
  | n + 1, .and _ p => dropConjuncts n p
  | _, _ => .ff

/-- The two remaining table clauses are projected from the parsed row itself. -/
def tableGuard : SProp' := dropConjuncts 26 FrameInEnsures.cxModExpReq.requires

theorem requires_of_parts (de : DefEnv) (F : Nat) (c : Ctx)
    (hs : SProp'.holds de F c scalarGuard) (ht : SProp'.holds de F c tableGuard) :
    SProp'.holds de F c FrameInEnsures.cxModExpReq.requires := by
  simp only [tableGuard, dropConjuncts, FrameInEnsures.cxModExpReq, scalarGuard,
    width, windows, pieces, zones, records, List.foldr, SProp'.holds] at hs ht ⊢
  tauto

/-- Discharge all scalar admission before consuming the remaining parsed table clauses. -/
theorem pre_of_top_tables (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires)
    (htables : underBinders cxDefs (F + 5) FrameInEnsures.cxModExpReq.binders (modCtx c v)
      (fun cc => SProp'.holds cxDefs (F + 5) cc tableGuard)) :
    FrameInEnsures.cxModExpReq.pre cxDefs (F + 5) (modCtx c v) := by
  show ∀ α : Nat → ℂ, _
  intro α
  exact requires_of_parts cxDefs (F + 5) _
    (scalar_guard_of_top F c _ v hv (modCtx_values c v hv) htop) (htables α)

#verify_clean scalar_guard_of_top
#verify_clean requires_of_parts
#verify_clean pre_of_top_tables
end FormalRV.Audit.CainXu2026.HoareModExpScalars
