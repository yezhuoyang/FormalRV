import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Syntax

/-!
# Third-loop A2 repair: the vent's symbolic price

This module prices the vent extracted from the parsed A2 candidate: `literalVent` is the vent with literal
arguments, `elab_literal` its elaboration and `vent_cost` its symbolic price. It is checked together with
the exact candidate-lowering declarations; it does not install A2 or claim the whole third-step resource
column.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2VentCost

open FormalRV.QParam FormalRV.Shor.Program.GateLang
open HoareLoop3AdderReadout (callEnv)
open HoareLoop3A2VentLowering (candidate statement cell source_shape)
open ResourceProof (gGadgets cxTableN gLoop1_vent_cost)

def literalVent (v : String → Nat) : Circ :=
  .forRange "b" (.lit 0) (.lit (v "ell" + 1))
    (.cif (.add (.add (.var "cb") (.var "ell")) (.var "b"))
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.lit (2 * v "w3")))
        (.ite (.testBit (.idx "Tanf" (.add (.lit (v "tOff")) (.var "S"))) (.var "b"))
          (.Rz (.add (.lit (v "ppBase")) (.var "S")) (.lit 0)) .skip)))

theorem elab_literal (G : Nat) (v : String → Nat) (aenv : ArrEnv) :
    elabAt candidate aenv (G + 5) (callEnv v) statement =
      elabAt gGadgets aenv (G + 5) (callEnv v) (literalVent v) := by
  simp only [source_shape, literalVent, cell, elab_forRange, elab_cif, elab_ite,
    elab_Rz, elab_skip]
  simp [callEnv, nexpr_eval, GPred.eval]

theorem vent_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (lenv : VarEnv)
    (tanf : Nat → Nat)
    (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tanf)) :
    (elabAt candidate aenv (G + 5) (callEnv v) statement).costN? 0 lenv aenv =
      some { cliff := cxTableN (2 * v "w3") (v "ell" + 1) (v "tOff") tanf } := by
  rw [elab_literal]
  exact gLoop1_vent_cost (callEnv v) lenv (G + 1) (2 * v "w3") (v "ell" + 1)
    (v "tOff") (v "ppBase") tanf (.lit (v "tOff")) _ ht (fun _ _ ↦ rfl)

#verify_clean elab_literal
#verify_clean vent_cost

end FormalRV.Audit.Gidney2025.HoareLoop3A2VentCost
