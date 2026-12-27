import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3A2.HoareLoop3A2Cost
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepParams

/-!
# Third-loop A2 repair: the step's price at its call site

This module prices the repaired third-loop step at its actual call site, after literal argument substitution
(`substitution`, `subst_idM`). It prices each statement of the substituted body (`copy_cost`,
`product_cost`, `table_cost`, `subtract_cost`, `readout_cost`, `release_cost`, `back_cost`, and the vent
`vent_cost` at `literalVent`), then the instantiated body (`instantiated_cost`) and the call (`call_cost`).
The caller environment is arbitrary, including variables shadowed by step parameters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2CallCost

open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.BasisCostAlgebra
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering
open HoareLoop3StepCall (params)
open ResourceProof
open TableLoop (tblLoopCirc tblInnerCirc tblCellCirc)

def substitution (v : String → Nat) : List (String × GExpr) :=
  params.zip (params.map (fun s ↦ .lit (v s)))

theorem subst_idM (v : String → Nat) :
    MapExpr.subst (substitution v) MapExpr.idM = MapExpr.idM := rfl

theorem copy_cost (G : Nat) (v : String → Nat) (high : Bool)
    (aenv : ArrEnv) (env lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) env ((copyS high).substE (substitution v))).costN?
      0 lenv aenv = some (cxCascadeCost (v "w3")) := by
  simp only [copyS, Circ.substE, subst_idM]
  rw [HoareLoop3A2Calls.cascade, HoareLoop3CopyContract.args]
  exact cxCascade_elab_cost env lenv (G + 29) _ _ _ _ _ .idM rfl _
    (by simp [substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])

theorem product_cost (G : Nat) (v : String → Nat) (hw : 0 < v "w3")
    (aenv : ArrEnv) (env lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) env (productS.substE (substitution v))).costN?
      0 lenv aenv = some (ppCost (2 * v "w3")) := by
  simp only [productS, Circ.substE, subst_idM, List.map_cons, List.map_nil]
  rw [HoareLoop3A2Calls.product]
  exact gPowerProduct_elab_cost env lenv (G + 25) _ _ _ .idM rfl _
    (by simp [kE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval]) (by omega)

theorem table_literal (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt candidate aenv (G + 4) env (tableS.substE (substitution v)) =
      elabAt gGadgets aenv (G + 4) env
        (tblLoopCirc (.lit (2 * v "w3")) (.lit (v "ell" + 1)) (.lit (v "ppBase"))
          (.lit (v "helpBase")) (.lit 3) (.lit (v "tOff"))) := by
  simp [tableS, tblLoopCirc, tblInnerCirc, tblCellCirc, Circ.substE, GPred.subst,
    FormalRV.Symbolic.NExpr.subst, substitution, params, kE, widthE, elab_forRange, elab_ite,
    elab_CX, elab_skip, nexpr_eval, GPred.eval]

theorem table_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env lenv : VarEnv)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt candidate aenv (G + 4) env (tableS.substE (substitution v))).costN?
      0 lenv aenv =
        some { cliff := cxTableN (2 * v "w3") (v "ell" + 1) (v "tOff") tb } := by
  rw [table_literal]
  exact gLookupPP_table_cost env lenv (G + 1) _ _ _ _ _ _ tb ht

theorem subtract_cost (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (aenv : ArrEnv) (env lenv : VarEnv) :
    (elabAt candidate aenv (G + 33) env (subtractS.substE (substitution v))).costN?
      0 lenv aenv =
        some { t := 7 * (e + 1), toff := e + 1, cliff := 14 * e + 13, meas := e + 1 } := by
  simp only [subtractS, Circ.substE, subst_idM, List.map_cons, List.map_nil,
    elab_embed, Circ.costN?]
  rw [HoareLoop3A2Calls.subtract]
  exact gidneyModAddSub_elab_cost env lenv (G + 14) _ _ .idM rfl e
    (by simpa [substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval] using! he)

theorem readout_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) env (readoutS.substE (substitution v))).costN?
      0 lenv aenv = some (mxDescCost (v "ell" + 1)) := by
  simp only [readoutS, Circ.substE, subst_idM]
  rw [HoareLoop3A2Calls.readout]
  exact mxDescending_elab_cost env lenv (G + 25) _ _ _ _ .idM rfl _
    (by simp [widthE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])

theorem release_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env lenv : VarEnv) :
    (elabAt candidate aenv (G + 32) env (releaseS.substE (substitution v))).costN?
      0 lenv aenv = some (ppRelCost (2 * v "w3")) := by
  simp only [releaseS, Circ.substE, subst_idM, List.map_cons, List.map_nil]
  rw [HoareLoop3A2Calls.release]
  exact gPowerProductRelease_elab_cost env lenv (G + 19) _ _ _ _ .idM rfl _
    (by simp [kE, substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])

theorem back_cost (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (aenv : ArrEnv) (env lenv : VarEnv) :
    (elabAt candidate aenv (G + 33) env (backS.substE (substitution v))).costN?
      0 lenv aenv = some (backCost (e + 1) (v "modulus")) := by
  simp only [backS, backArgs, Circ.substE, subst_idM, List.map_cons, List.map_nil,
    elab_embed, Circ.costN?]
  rw [HoareLoop3A2Calls.addback]
  exact gidneyModAddBackRec_elab_cost env lenv (G + 8) _ _ _ _ .idM rfl e _
    (by simpa [substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval] using! he)
    (by simp [substitution, params, FormalRV.Symbolic.NExpr.subst, nexpr_eval])

def literalVent (v : String → Nat) : Circ :=
  .forRange "b" (.lit 0) (.lit (v "ell" + 1))
    (.cif (.add (.add (.lit (v "cb")) (.lit (v "ell"))) (.var "b"))
      (.forRange "S" (.lit 0) (.pow (.lit 2) (.lit (2 * v "w3")))
        (.ite (.testBit (.idx "Tanf" (.add (.lit (v "tOff")) (.var "S"))) (.var "b"))
          (.Rz (.add (.lit (v "ppBase")) (.var "S")) (.lit 0)) .skip)))

theorem vent_literal (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt candidate aenv (G + 5) env (ventS.substE (substitution v)) =
      elabAt gGadgets aenv (G + 5) env (literalVent v) := by
  simp [ventS, HoareLoop3A2VentLowering.source_shape, HoareLoop3A2VentLowering.cell,
    literalVent, Circ.substE, GPred.subst, FormalRV.Symbolic.NExpr.subst, substitution, params,
    elab_forRange, elab_cif, elab_ite, elab_Rz, elab_skip, nexpr_eval, GPred.eval]

theorem vent_cost (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env lenv : VarEnv)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt candidate aenv (G + 5) env (ventS.substE (substitution v))).costN?
      0 lenv aenv =
        some { cliff := cxTableN (2 * v "w3") (v "ell" + 1) (v "tOff") tb } := by
  rw [vent_literal]
  exact gLoop1_vent_cost env lenv (G + 1) (2 * v "w3") (v "ell" + 1)
    (v "tOff") (v "ppBase") tb (.lit (v "tOff")) _ ht (fun _ _ ↦ rfl)

theorem instantiated_cost (G : Nat) (v : String → Nat) (e : Nat)
    (he : v "ell" = e + 1) (hw : 0 < v "w3") (aenv : ArrEnv) (env lenv : VarEnv)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt candidate aenv (G + 44) env (body.substE (substitution v))).costN?
      0 lenv aenv = some (HoareLoop3A2Cost.cost v e tb) := by
  rw [body_shape]
  simp only [Circ.substE, elab_seq]
  refine (cost_seq (copy_cost (G + 11) v true aenv env lenv)
    (cost_seq (copy_cost (G + 10) v false aenv env lenv)
      (cost_seq (product_cost (G + 9) v hw aenv env lenv)
        (cost_seq (table_cost (G + 36) v aenv env lenv tb ht)
          (cost_seq (subtract_cost (G + 6) v e he aenv env lenv)
            (cost_seq (readout_cost (G + 6) v aenv env lenv)
              (cost_seq (vent_cost (G + 32) v aenv env lenv tb ht)
                (cost_seq (release_cost (G + 4) v aenv env lenv)
                  (cost_seq (back_cost (G + 2) v e he aenv env lenv)
                    (cost_seq (copy_cost (G + 2) v false aenv env lenv)
                      (copy_cost (G + 2) v true aenv env lenv))))))))))).trans ?_
  simp only [Option.some_inj, cost_add_eq, HoareLoop3A2Cost.cost, l3StepCoreCost,
    cxCascadeCost, ppCost, ppRelCost, lookupPPCost, mxDescCost, backCost, he,
    Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
  and_intros <;> first | omega | trivial

theorem call_cost (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (hw : 0 < v "w3") (aenv : ArrEnv) (env lenv : VarEnv)
    (args : List GExpr) (ha : args.map (fun x ↦ x.eval env aenv) = params.map v)
    (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt candidate aenv (G + 45) env (.call "gLoop3Step" args m)).costN?
      0 lenv aenv = some (HoareLoop3A2Cost.cost v e tb) := by
  obtain ⟨d, hd, hp, hb⟩ : ∃ d, GadgetEnv.find candidate "gLoop3Step" = some d ∧
      d.params = params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩
  have hl : args.map (fun x ↦ GExpr.lit (x.eval env aenv)) =
      params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using! congrArg (List.map GExpr.lit) ha
  rw [elab_call_idM candidate aenv (G + 44) env hd args hm, hp, hb, hl]
  exact instantiated_cost G v e he hw aenv env lenv tb ht

#verify_clean subst_idM
#verify_clean copy_cost
#verify_clean product_cost
#verify_clean table_literal
#verify_clean table_cost
#verify_clean subtract_cost
#verify_clean readout_cost
#verify_clean release_cost
#verify_clean back_cost
#verify_clean vent_literal
#verify_clean vent_cost
#verify_clean instantiated_cost
#verify_clean call_cost

end FormalRV.Audit.Gidney2025.HoareLoop3A2CallCost
