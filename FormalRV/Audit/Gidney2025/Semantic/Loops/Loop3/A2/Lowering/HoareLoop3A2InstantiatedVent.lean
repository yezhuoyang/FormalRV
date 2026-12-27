import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2InstantiatedLeaves

/-!
# A2 candidate vent after literal substitution

This module lowers the parsed candidate vent after call-by-value substitution, in any caller environment:
`source_shape` reads the substituted vent, and `cell_lower`, `row_lower` and `vent_lower` lower one cell,
one row and the whole vent.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2InstantiatedVent

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_cif)
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering (ventS ventC values)
open HoareLoop3A2CallCost (substitution)
open HoareLoop1Lowering (zRow mxBase ventCommand)

def cell (v : String → Nat) : Circ :=
  .ite (.testBit (.idx "Tanf" (.add (.lit (v "tOff")) (.var "S"))) (.var "b"))
    (.Rz (.add (.lit (v "ppBase")) (.var "S")) (.lit 0)) .skip

theorem source_shape (v : String → Nat) : ventS.substE (substitution v) =
    .forRange "b" (.lit 0) (.add (.lit (v "ell")) (.lit 1))
      (.cif (.add (.add (.lit (v "cb")) (.lit (v "ell"))) (.var "b"))
        (.forRange "S" (.lit 0) (.pow (.lit 2) (.mul (.lit 2) (.lit (v "w3"))))
          (cell v))) := by
  rw [ventS, HoareLoop3A2VentLowering.source_shape]
  simp [HoareLoop3A2VentLowering.cell, cell, Circ.substE, GPred.subst, FormalRV.Symbolic.NExpr.subst,
    substitution, HoareLoop3StepCall.params]

theorem cell_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (b s : Nat) (hb : (GExpr.var "b").eval eenv aenv = b)
    (hs : (GExpr.var "S").eval eenv aenv = s) :
    (elabAt candidate aenv (G + 2) eenv (cell v)).toBaseCom aenv (v "dim") venv 0 =
      some (if (arrAt aenv "Tanf" (v "tOff" + s)).testBit b then
        Com.embedU (BaseUCom.Rz (-Real.pi) (v "ppBase" + s)) else Com.cskip) := by
  have hg : (GPred.testBit (.idx "Tanf" (.add (.lit (v "tOff")) (.var "S")))
      (.var "b")).eval eenv aenv = (arrAt aenv "Tanf" (v "tOff" + s)).testBit b := by
    change Nat.testBit (arrAt aenv "Tanf" (v "tOff" + (GExpr.var "S").eval eenv aenv))
      ((GExpr.var "b").eval eenv aenv) = _
    rw [hs, hb]
  rw [cell, elab_ite, hg]
  by_cases h : (arrAt aenv "Tanf" (v "tOff" + s)).testBit b
  · rw [ite_eq_left h, ite_eq_left h, elab_Rz]
    have he : (GExpr.add (.lit (v "ppBase")) (.var "S")).eval eenv aenv =
        v "ppBase" + s := by change v "ppBase" + _ = _; rw [hs]
    rw [he]
    show some (Com.embedU (BaseUCom.Rz
      (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit ((GExpr.lit 0).eval eenv aenv)).eval venv aenv)))
      (0 + (GExpr.lit (v "ppBase" + s)).eval venv aenv))) = _
    simp only [nexpr_eval, pow_zero, div_one, Nat.zero_add]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem row_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (b : Nat) :
    (elabAt candidate aenv (G + 3) (("b", b) :: env)
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.mul (.lit 2) (.lit (v "w3"))))
        (cell v))).toBaseCom aenv (v "dim") env 0 = some (zRow (values v) 0 aenv b) := by
  rw [elab_forRange]
  change (unrollAsc (fun s ↦ elabAt candidate aenv (G + 2)
    (("S", 0 + s) :: ("b", b) :: env) (cell v)) (2 ^ (2 * v "w3") - 0)).toBaseCom
      aenv (v "dim") env 0 = _
  rw [Nat.sub_zero, zRow, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (2 ^ (2 * v "w3")) (fun s _ ↦ ?_)
  simpa [values, HoareLoop3A2VentLowering.values] using! cell_lower G v aenv _ env b s
    (by simp [nexpr_eval]) (by simp [nexpr_eval])

theorem vent_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 5) env (ventS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (ventC v aenv) := by
  rw [source_shape, elab_forRange]
  change (unrollAsc (fun b ↦ elabAt candidate aenv (G + 4) (("b", 0 + b) :: env)
    (.cif (.add (.add (.lit (v "cb")) (.lit (v "ell"))) (.var "b"))
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.mul (.lit 2) (.lit (v "w3"))))
        (cell v)))) (v "ell" + 1 - 0)).toBaseCom aenv (v "dim") env 0 = _
  rw [Nat.sub_zero, ventC, ventCommand, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine ExE.toBaseCom_unrollAsc_lt aenv env 0 _ _ (v "ell" + 1) (fun b _ ↦ ?_)
  have hr : (GExpr.add (.add (.lit (v "cb")) (.lit (v "ell"))) (.var "b")).eval
      (("b", 0 + b) :: env) aenv = mxBase (values v) 0 + b := by
    simp [values, HoareLoop3A2VentLowering.record_base, nexpr_eval]
  rw [elab_cif, hr, Nat.zero_add]
  exact toBaseCom_cif aenv (v "dim") env _ _ _ (row_lower G v aenv env b)

#verify_clean source_shape
#verify_clean cell_lower
#verify_clean row_lower
#verify_clean vent_lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2InstantiatedVent
