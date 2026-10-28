import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Syntax
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Calls
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2VentLowering
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3CopyGeometry

/-!
# Parsed eleven-statement A2 candidate and its lowering

This module lowers the actual parsed eleven-statement A2 candidate: it defines the commands of its
statements (`copyC`, `productC`, `tableC`, `subtractC`, `readoutC`, `ventC`, `releaseC`, `backC`) and
the whole `command`, lowers each statement (`copy_lower` through `back_lower`), and proves `body_lower`:
the candidate's body lowers to `command`. This binds the whole proposed body without installing the
transcription repair; the source row, resource column and callers must be migrated together.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Lowering

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open HoareLoop3A2Calls (candidate)
open HoareLoop3AdderReadout (callEnv)
open ResourceProof (gGadgets)
open LookupPP (ppCom)
open TableLoop (tblLoopCirc tblAllCom tbl_loop_lower)

def values := HoareLoop3A2VentLowering.values
def backBase (v : String → Nat) := v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" + 2 * v "ell"
noncomputable def copyC (v : String → Nat) (high : Bool) : BaseCom (v "dim") :=
  HoareCascadeContract.command (HoareLoop3CopyContract.values v high)
noncomputable def productC (v : String → Nat) : BaseCom (v "dim") :=
  ppCom (v "dim") (v "addrBase") (v "ppBase") (2 * v "w3")
noncomputable def tableC (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  tblAllCom (v "dim") (arrAt aenv "Tanf") (v "tOff") (v "ppBase") (v "helpBase")
    3 (v "ell" + 1) (2 ^ (2 * v "w3"))
noncomputable def subtractC (v : String → Nat) : BaseCom (v "dim") :=
  ConstAdders.addNoCarryComAt (v "dim") (v "helpBase") (v "ell" + 1) (v "cb")
noncomputable def readoutC (v : String → Nat) : BaseCom (v "dim") :=
  HoareReadoutContracts.mxChain (v "dim") (v "helpBase") 3
    (v "cb" + v "ell") (v "ell" + 1)
noncomputable def ventC (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  HoareLoop1Lowering.ventCommand (values v) 0 aenv
noncomputable def releaseC (v : String → Nat) : BaseCom (v "dim") :=
  PPRelease.ppReleaseCom (v "dim") (2 * v "w3") (v "addrBase") (v "ppBase")
    (v "cb" + 2 * v "ell" + 1) PPRelease.lamCZ
noncomputable def backC (v : String → Nat) : BaseCom (v "dim") :=
  HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell") (v "modulus")
    (backBase v) (v "rslot" - backBase v)
noncomputable def command (v : String → Nat) (aenv : ArrEnv) : BaseCom (v "dim") :=
  .useq (copyC v true) (.useq (copyC v false) (.useq (productC v)
    (.useq (tableC v aenv) (.useq (subtractC v) (.useq (readoutC v)
      (.useq (ventC v aenv) (.useq (releaseC v) (.useq (backC v)
        (.useq (copyC v false) (copyC v true))))))))))

theorem copy_lower (G : Nat) (v : String → Nat) (high : Bool) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) (copyS high)).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (copyC v high) := by
  rw [copyS, HoareLoop3A2Calls.cascade]
  exact HoareCascadeContract.call_lower (G + 29) (HoareLoop3CopyContract.values v high)
    aenv (callEnv v) _ (HoareLoop3CopyContract.argument_values v high aenv)

theorem product_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) productS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (productC v) := by
  rw [productS, HoareLoop3A2Calls.product]
  exact HoareLoop1Lowering.pp_call_lower (G + 25) (v "dim") aenv (callEnv v) _ _ _
    (2 * v "w3") (v "addrBase") (v "ppBase")
    (by simp [kE, callEnv, nexpr_eval]) (by simp [callEnv, nexpr_eval])
    (by simp [callEnv, nexpr_eval])

theorem table_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 4) (callEnv v) tableS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (tableC v aenv) := by
  change (elabAt gGadgets aenv (G + 4) (callEnv v)
    (tblLoopCirc kE widthE (.var "ppBase") (.var "helpBase") (.lit 3) (.var "tOff"))).toBaseCom
      aenv (v "dim") (callEnv v) 0 = _
  exact tbl_loop_lower (v "dim") (2 * v "w3") (v "tOff") (v "ppBase")
    (v "helpBase") 3 (v "ell" + 1) G _ _ _ _ _ _ aenv (callEnv v) (callEnv v)
    (by simp [kE, callEnv, nexpr_eval]) (fun x ↦ by simp [widthE, callEnv, nexpr_eval])
    (fun x y ↦ by simp [callEnv, nexpr_eval]) (fun x y ↦ by simp [callEnv, nexpr_eval])
    (fun x y ↦ by simp [callEnv, nexpr_eval]) (fun x y ↦ rfl)

theorem subtract_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 33) (callEnv v) subtractS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (subtractC v) := by
  rw [subtractS, elab_embed, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
  change (elabAt candidate aenv (G + 32) (callEnv v)
    (.call "gidneyModAddSub" [.var "ell", .var "cb"] .idM)).toBaseCom
      aenv (v "dim") (callEnv v) (v "helpBase") = _
  rw [HoareLoop3A2Calls.subtract]
  exact HoareModAddSubPlacement.call_lower (v "dim") (v "helpBase") (v "ell") (v "cb")
    (G + 11) (callEnv v) aenv _ (by simp [callEnv, nexpr_eval])

theorem readout_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) readoutS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (readoutC v) := by
  rw [readoutS, HoareLoop3A2Calls.readout]
  exact HoareLoop1ReadoutContract.call_lower (v "dim") (v "ell" + 1) (v "helpBase") 3
    (v "cb" + v "ell") (G + 26) (callEnv v) aenv _ (by simp [widthE, callEnv, nexpr_eval])

theorem vent_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 5) (callEnv v) ventS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (ventC v aenv) :=
  HoareLoop3A2VentLowering.vent_lower G v aenv

theorem release_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) releaseS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (releaseC v) := by
  rw [releaseS, HoareLoop3A2Calls.release]
  exact HoareLoop1Lowering.release_call_lower (G + 22) (v "dim") aenv (callEnv v) _ _ _ _
    (2 * v "w3") (v "addrBase") (v "ppBase") (v "cb" + 2 * v "ell" + 1)
    (by simp [kE, callEnv, nexpr_eval]) (by simp [callEnv, nexpr_eval])
    (by simp [callEnv, nexpr_eval]) (by simp [releaseE, callEnv, nexpr_eval])

theorem back_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 33) (callEnv v) backS).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (backC v) := by
  rw [backS, elab_embed, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, Nat.zero_add]
  change (elabAt candidate aenv (G + 32) (callEnv v)
    (.call "gidneyModAddBackRec" backArgs .idM)).toBaseCom
      aenv (v "dim") (callEnv v) (v "helpBase") = _
  rw [backArgs, HoareLoop3A2Calls.addback]
  exact HoareModAddBackPlacement.call_lower (G + 6) (v "dim") (v "helpBase") (v "ell")
    (v "modulus") (backBase v) (v "rslot" - backBase v) (callEnv v) aenv backArgs
    (by simp [backArgs, backE, backBase, kE, callEnv, nexpr_eval])

theorem body_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    (elabAt candidate aenv (G + 44) (callEnv v) body).toBaseCom
      aenv (v "dim") (callEnv v) 0 = some (command v aenv) := by
  rw [body_shape, command, elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (copy_lower (G + 11) v true aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (copy_lower (G + 10) v false aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (product_lower (G + 9) v aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (table_lower (G + 36) v aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (subtract_lower (G + 6) v aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (readout_lower (G + 6) v aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (vent_lower (G + 32) v aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (release_lower (G + 4) v aenv) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _ (back_lower (G + 2) v aenv) ?_
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") _ 0 _ _ _ _
    (copy_lower (G + 2) v false aenv) (copy_lower (G + 2) v true aenv)

#verify_clean body_shape
#verify_clean copy_lower
#verify_clean product_lower
#verify_clean table_lower
#verify_clean subtract_lower
#verify_clean readout_lower
#verify_clean vent_lower
#verify_clean release_lower
#verify_clean back_lower
#verify_clean body_lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2Lowering
