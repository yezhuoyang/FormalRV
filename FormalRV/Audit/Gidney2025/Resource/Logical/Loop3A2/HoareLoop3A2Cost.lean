import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Syntax
import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3A2.HoareLoop3A2VentCost
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.ModAddLeaves

/-!
# Third-loop A2 repair: the candidate body's resource vector

This module computes the exact symbolic resource vector of the parsed eleven-statement A2 candidate for the
third loop's step: one price per statement (`copy_cost`, `product_cost`, `table_cost`, `subtract_cost`,
`readout_cost`, `release_cost`, `back_cost`), the vector `cost` and the body's price `body_cost`. The added
ANF vent contributes only its counted Clifford gates. This is candidate evidence; binding it to the
canonical source's resource column is separate.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Cost

open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisCostAlgebra
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering
open HoareLoop3AdderReadout (callEnv)
open ResourceProof
open TableLoop (tblLoopCirc tblInnerCirc tblCellCirc)

theorem copy_cost (G : Nat) (v : String → Nat) (high : Bool)
    (aenv : ArrEnv) (lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) (copyS high)).costN? 0 lenv aenv =
      some (cxCascadeCost (v "w3")) := by
  rw [copyS, HoareLoop3A2Calls.cascade, HoareLoop3CopyContract.args]
  exact cxCascade_elab_cost (callEnv v) lenv (G + 29) _ _ _ _ _ .idM rfl _
    (by simp [callEnv, nexpr_eval])

theorem product_cost (G : Nat) (v : String → Nat) (hw : 0 < v "w3")
    (aenv : ArrEnv) (lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) productS).costN? 0 lenv aenv =
      some (ppCost (2 * v "w3")) := by
  rw [productS, HoareLoop3A2Calls.product]
  exact gPowerProduct_elab_cost (callEnv v) lenv (G + 25) _ _ _ .idM rfl _
    (by simp [kE, callEnv, nexpr_eval]) (by omega)

theorem table_literal (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    elabAt candidate aenv (G + 4) (callEnv v) tableS =
      elabAt gGadgets aenv (G + 4) (callEnv v)
        (tblLoopCirc (.lit (2 * v "w3")) (.lit (v "ell" + 1)) (.lit (v "ppBase"))
          (.lit (v "helpBase")) (.lit 3) (.lit (v "tOff"))) := by
  simp only [tableS, tblLoopCirc, tblInnerCirc, tblCellCirc, elab_forRange,
    elab_ite, elab_CX, elab_skip]
  simp [kE, widthE, callEnv, nexpr_eval, GPred.eval]

theorem table_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (lenv : VarEnv)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt candidate aenv (G + 4) (callEnv v) tableS).costN? 0 lenv aenv =
      some { cliff := cxTableN (2 * v "w3") (v "ell" + 1) (v "tOff") tb } := by
  rw [table_literal]
  exact gLookupPP_table_cost (callEnv v) lenv (G + 1) _ _ _ _ _ _ tb ht

theorem subtract_cost (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (aenv : ArrEnv) (lenv : VarEnv) :
    (elabAt candidate aenv (G + 33) (callEnv v) subtractS).costN? 0 lenv aenv =
      some { t := 7 * (e + 1), toff := e + 1, cliff := 14 * e + 13, meas := e + 1 } := by
  rw [subtractS, elab_embed]
  change (elabAt candidate aenv (G + 32) (callEnv v)
    (.call "gidneyModAddSub" [.var "ell", .var "cb"] .idM)).costN? 0 lenv aenv = _
  rw [HoareLoop3A2Calls.subtract]
  exact gidneyModAddSub_elab_cost (callEnv v) lenv (G + 14) _ _ .idM rfl e
    (by simpa [callEnv, nexpr_eval] using! he)

theorem readout_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) readoutS).costN? 0 lenv aenv =
      some (mxDescCost (v "ell" + 1)) := by
  rw [readoutS, HoareLoop3A2Calls.readout]
  exact mxDescending_elab_cost (callEnv v) lenv (G + 25) _ _ _ _ .idM rfl _
    (by simp [widthE, callEnv, nexpr_eval])

theorem release_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) (callEnv v) releaseS).costN? 0 lenv aenv =
      some (ppRelCost (2 * v "w3")) := by
  rw [releaseS, HoareLoop3A2Calls.release]
  exact gPowerProductRelease_elab_cost (callEnv v) lenv (G + 19) _ _ _ _ .idM rfl _
    (by simp [kE, callEnv, nexpr_eval])

theorem back_cost (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (aenv : ArrEnv) (lenv : VarEnv) :
    (elabAt candidate aenv (G + 33) (callEnv v) backS).costN? 0 lenv aenv =
      some (backCost (e + 1) (v "modulus")) := by
  rw [backS, elab_embed]
  change (elabAt candidate aenv (G + 32) (callEnv v)
    (.call "gidneyModAddBackRec" backArgs .idM)).costN? 0 lenv aenv = _
  rw [backArgs, HoareLoop3A2Calls.addback]
  exact gidneyModAddBackRec_elab_cost (callEnv v) lenv (G + 8) _ _ _ _ .idM rfl e _
    (by simpa [callEnv, nexpr_eval] using! he) (by simp [callEnv, nexpr_eval])

def cost (v : String → Nat) (e : Nat) (tb : Nat → Nat) : Cost :=
  l3StepCoreCost (v "w3") e (v "tOff") (v "modulus") tb +
    { cliff := cxTableN (2 * v "w3") (e + 2) (v "tOff") tb }

theorem body_cost (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (hw : 0 < v "w3") (aenv : ArrEnv) (lenv : VarEnv)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt candidate aenv (G + 44) (callEnv v) body).costN? 0 lenv aenv =
      some (cost v e tb) := by
  rw [body_shape]
  simp only [elab_seq]
  refine (cost_seq (copy_cost (G + 11) v true aenv lenv)
    (cost_seq (copy_cost (G + 10) v false aenv lenv)
      (cost_seq (product_cost (G + 9) v hw aenv lenv)
        (cost_seq (table_cost (G + 36) v aenv lenv tb ht)
          (cost_seq (subtract_cost (G + 6) v e he aenv lenv)
            (cost_seq (readout_cost (G + 6) v aenv lenv)
              (cost_seq (HoareLoop3A2VentCost.vent_cost (G + 32) v aenv lenv tb ht)
                (cost_seq (release_cost (G + 4) v aenv lenv)
                  (cost_seq (back_cost (G + 2) v e he aenv lenv)
                    (cost_seq (copy_cost (G + 2) v false aenv lenv)
                      (copy_cost (G + 2) v true aenv lenv))))))))))).trans ?_
  simp only [Option.some_inj, cost_add_eq, cost, l3StepCoreCost, cxCascadeCost,
    ppCost, ppRelCost, lookupPPCost, mxDescCost, backCost, he, Cost.mk.injEq,
    show e + 1 + 1 = e + 2 from rfl]
  and_intros <;> first | omega | trivial

#verify_clean copy_cost
#verify_clean product_cost
#verify_clean table_literal
#verify_clean table_cost
#verify_clean subtract_cost
#verify_clean readout_cost
#verify_clean release_cost
#verify_clean back_cost
#verify_clean body_cost

end FormalRV.Audit.Gidney2025.HoareLoop3A2Cost
