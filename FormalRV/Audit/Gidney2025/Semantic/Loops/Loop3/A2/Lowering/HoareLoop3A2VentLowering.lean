import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Syntax
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Lowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Geometry

/-!
# Lowering of the A2 candidate's vent

This module lowers the vent extracted from the parsed A2 candidate, binding the proposed statement to the
maintained command: `record_base` places its records, and `cell_lower`, `row_lower` and `vent_lower`
lower one cell, one row and the whole vent. The canonical source is unchanged, and this module does not
prove the third-loop source row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2VentLowering

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_cif)
open HoareLoop3AdderReadout (callEnv)
open HoareLoop1Lowering (zRow mxBase ventCommand)

theorem record_base (v : String → Nat) : mxBase (values v) 0 = v "cb" + v "ell" := by
  simp [mxBase, HoareLoop1AdderContract.recordBase, values]

theorem cell_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (eenv : VarEnv)
    (b s : Nat)
    (hb : (GExpr.var "b").eval eenv aenv = b)
    (hs : (GExpr.var "S").eval eenv aenv = s)
    (ht : (GExpr.var "tOff").eval eenv aenv = v "tOff")
    (hp : (GExpr.var "ppBase").eval eenv aenv = v "ppBase") :
    (elabAt candidate aenv (G + 2) eenv cell).toBaseCom
      aenv (v "dim") (callEnv v) 0 =
      some (if (arrAt aenv "Tanf" (v "tOff" + s)).testBit b then
        Com.embedU (BaseUCom.Rz (-Real.pi) (v "ppBase" + s)) else Com.cskip) := by
  have hg : (GPred.testBit (.idx "Tanf" (.add (.var "tOff") (.var "S")))
      (.var "b")).eval eenv aenv = (arrAt aenv "Tanf" (v "tOff" + s)).testBit b := by
    change Nat.testBit (arrAt aenv "Tanf" ((GExpr.var "tOff").eval eenv aenv +
      (GExpr.var "S").eval eenv aenv)) ((GExpr.var "b").eval eenv aenv) = _
    rw [ht, hs, hb]
  rw [cell, elab_ite, hg]
  by_cases h : (arrAt aenv "Tanf" (v "tOff" + s)).testBit b
  · rw [ite_eq_left h, ite_eq_left h, elab_Rz]
    have he : (GExpr.add (.var "ppBase") (.var "S")).eval eenv aenv =
        v "ppBase" + s := by
      change (GExpr.var "ppBase").eval eenv aenv + (GExpr.var "S").eval eenv aenv = _
      rw [hp, hs]
    rw [he]
    show some (Com.embedU (BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit ((GExpr.lit 0).eval eenv aenv)).eval
        (callEnv v) aenv)))
      (0 + (GExpr.lit (v "ppBase" + s)).eval (callEnv v) aenv))) = _
    simp only [nexpr_eval, pow_zero, div_one, Nat.zero_add]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem row_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (b : Nat) :
    (elabAt candidate aenv (G + 3) (("b", b) :: callEnv v)
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) cell)).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (zRow (values v) 0 aenv b) := by
  rw [elab_forRange]
  have hn : (GExpr.pow (.lit 2) (.mul (.lit 2) (.var "w3"))).eval
      (("b", b) :: callEnv v) aenv - (GExpr.lit 0).eval
      (("b", b) :: callEnv v) aenv = 2 ^ (2 * v "w3") := by
    simp [callEnv, nexpr_eval]
  rw [hn, zRow, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv (callEnv v) 0 _ _ (2 ^ (2 * v "w3"))
    (fun s _ ↦ ?_)
  simpa [values] using! cell_lower G v aenv _ b s
    (by simp [nexpr_eval]) (by simp [nexpr_eval])
    (by simp [callEnv, nexpr_eval]) (by simp [callEnv, nexpr_eval])

theorem vent_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 5) (callEnv v) statement).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (ventCommand (values v) 0 aenv) := by
  rw [source_shape, elab_forRange]
  have hn : (GExpr.add (.var "ell") (.lit 1)).eval (callEnv v) aenv -
      (GExpr.lit 0).eval (callEnv v) aenv = v "ell" + 1 := by
    simp [callEnv, nexpr_eval]
  rw [hn, ventCommand, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv (callEnv v) 0 _ _ (v "ell" + 1) (fun b _ ↦ ?_)
  have hr : (GExpr.add (.add (.var "cb") (.var "ell")) (.var "b")).eval
      (("b", (GExpr.lit 0).eval (callEnv v) aenv + b) :: callEnv v) aenv =
      mxBase (values v) 0 + b := by
    simp [record_base, callEnv, nexpr_eval]
  rw [elab_cif, hr, show (GExpr.lit 0).eval (callEnv v) aenv + b = b by simp [nexpr_eval]]
  exact toBaseCom_cif aenv (v "dim") (callEnv v) _ _ _ (row_lower G v aenv b)

#verify_clean source_shape
#verify_clean record_base
#verify_clean cell_lower
#verify_clean row_lower
#verify_clean vent_lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2VentLowering
