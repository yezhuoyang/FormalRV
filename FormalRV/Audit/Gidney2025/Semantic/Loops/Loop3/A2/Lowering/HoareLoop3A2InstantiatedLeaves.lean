import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Lowering

/-!
# A2 candidate's leaf calls after literal substitution

This module lowers the candidate's actual leaf calls after QParam's literal argument substitution
`substitution` of the formals `HoareLoop3StepCall.params`: the copies, the product, the subtraction, the readout, the
release, the add-back and the inline table (`copy_lower`, `product_lower`, `subtract_lower`,
`readout_lower`, `release_lower`, `back_lower`, `table_lower`). The caller environment is arbitrary,
including bindings shadowed by the callee parameters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2InstantiatedLeaves

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering
open HoareLoop3CopyContract (copyC)
open ResourceProof (gGadgets)

def substitution (v : String → Nat) : List (String × GExpr) :=
  HoareLoop3StepCall.params.zip (HoareLoop3StepCall.params.map (fun s ↦ .lit (v s)))

theorem subst_idM (v : String → Nat) :
    MapExpr.subst (substitution v) MapExpr.idM = MapExpr.idM := rfl

theorem copy_lower (G : Nat) (v : String → Nat) (high : Bool) (aenv : ArrEnv)
    (env : VarEnv) :
    (elabAt candidate aenv (G + 32) env ((copyS high).substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (copyC v high) := by
  simp only [copyS, Circ.substE, subst_idM]
  rw [HoareLoop3A2Calls.cascade]
  apply HoareCascadeContract.call_lower (G + 29) (HoareLoop3CopyContract.values v high)
  cases high <;> simp [HoareLoop3CopyContract.args, HoareLoop3CopyContract.values,
    substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem product_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 32) env (productS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (productC v) := by
  simp only [productS, Circ.substE, subst_idM]
  rw [HoareLoop3A2Calls.product]
  apply HoareLoop1Lowering.pp_call_lower (G + 25) (v "dim") aenv env
  all_goals simp [kE, substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem subtract_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 33) env (subtractS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (subtractC v) := by
  simp only [subtractS, Circ.substE, subst_idM, List.map_cons, List.map_nil]
  rw [elab_embed, Circ.toBaseCom]
  have he : ((GExpr.var "helpBase").subst (substitution v)).eval env aenv =
      v "helpBase" := by simp [substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  rw [he, Nat.zero_add, HoareLoop3A2Calls.subtract]
  apply HoareModAddSubPlacement.call_lower (v "dim") (v "helpBase") (v "ell") (v "cb")
    (G + 11) env aenv
  simp [substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem readout_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 32) env (readoutS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (readoutC v) := by
  simp only [readoutS, Circ.substE, subst_idM]
  rw [HoareLoop3A2Calls.readout]
  apply HoareLoop1ReadoutContract.call_lower (v "dim") (v "ell" + 1) (v "helpBase") 3
    (v "cb" + v "ell") (G + 26) env aenv
  simp [widthE, substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem release_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 32) env (releaseS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (releaseC v) := by
  simp only [releaseS, Circ.substE, subst_idM]
  rw [HoareLoop3A2Calls.release]
  apply HoareLoop1Lowering.release_call_lower (G + 22) (v "dim") aenv env
  all_goals simp [kE, releaseE, substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem back_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 33) env (backS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (backC v) := by
  simp only [backS, backArgs, Circ.substE, subst_idM, List.map_cons, List.map_nil]
  rw [elab_embed, Circ.toBaseCom]
  have he : ((GExpr.var "helpBase").subst (substitution v)).eval env aenv =
      v "helpBase" := by simp [substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]
  rw [he, Nat.zero_add, HoareLoop3A2Calls.addback]
  apply HoareModAddBackPlacement.call_lower (G + 6) (v "dim") (v "helpBase") (v "ell")
    (v "modulus") (backBase v) (v "rslot" - backBase v) env aenv
  simp [backE, backBase, kE, substitution, HoareLoop3StepCall.params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem table_shape (v : String → Nat) : tableS.substE (substitution v) =
    TableLoop.tblLoopCirc ((GExpr.lit 2).mul (.lit (v "w3")))
      ((GExpr.lit (v "ell")).add (.lit 1)) (.lit (v "ppBase")) (.lit (v "helpBase"))
      (.lit 3) (.lit (v "tOff")) := by
  simp [tableS, TableLoop.tblLoopCirc, TableLoop.tblInnerCirc, TableLoop.tblCellCirc,
    Circ.substE, GPred.subst, FormalRV.Symbolic.NExpr.subst, substitution, HoareLoop3StepCall.params, kE, widthE]

theorem table_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 4) env (tableS.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (tableC v aenv) := by
  rw [table_shape]
  change (elabAt gGadgets aenv (G + 4) env (TableLoop.tblLoopCirc _ _ _ _ _ _)).toBaseCom
    aenv (v "dim") env 0 = _
  exact TableLoop.tbl_loop_lower (v "dim") (2 * v "w3") (v "tOff") (v "ppBase")
    (v "helpBase") 3 (v "ell" + 1) G _ _ _ _ _ _ aenv env env rfl (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

#verify_clean subst_idM
#verify_clean copy_lower
#verify_clean product_lower
#verify_clean subtract_lower
#verify_clean readout_lower
#verify_clean release_lower
#verify_clean back_lower
#verify_clean table_shape
#verify_clean table_lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2InstantiatedLeaves
