import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2InstantiatedVent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Consume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Channel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2WorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2Footprint
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2TargetDensity
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2InputExact
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Condition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2Callees

/-!
# A2 candidate row bound to an actual QParam call

This module binds the repaired candidate's consumed row to an actual QParam call. `instantiated_lower`
lowers the body at literal substitution, and `call_lower` shows that the parsed call
`.call "gLoop3Step" args .idM` in the candidate's gadget table, at any caller arguments evaluating to the
formals, lowers to the candidate's lowered command. Literal substitution and the caller's environment
use the maintained elaborator.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Call

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3A2Calls (candidate)
open HoareLoop3A2Lowering (body body_shape command)
open HoareLoop3A2CallCost (substitution)
open HoareLoop3A2InstantiatedLeaves (copy_lower product_lower table_lower subtract_lower readout_lower
  release_lower back_lower)
open HoareLoop3A2InstantiatedVent (vent_lower)
open HoareLoop3A2Family (row)
open HoareLoop3StepValue (fuel)
open HoareLoop3State (state)
open ResourceProof (gDefs)

theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt candidate aenv (G + 44) env (body.substE (substitution v))).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv) := by
  rw [body_shape]
  simp only [Circ.substE]
  rw [command, elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (copy_lower (G + 11) v true aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (copy_lower (G + 10) v false aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (product_lower (G + 9) v aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (table_lower (G + 36) v aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (subtract_lower (G + 6) v aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (readout_lower (G + 6) v aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (vent_lower (G + 32) v aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (release_lower (G + 4) v aenv env) ?_
  rw [elab_seq]
  refine toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (back_lower (G + 2) v aenv env) ?_
  rw [elab_seq]
  exact toBaseCom_seq_some aenv (v "dim") env 0 _ _ _ _
    (copy_lower (G + 2) v false aenv env) (copy_lower (G + 2) v true aenv env)

theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) = HoareLoop3StepCall.params.map v) :
    (elabAt candidate aenv (G + 45) env (.call "gLoop3Step" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv) := by
  obtain ⟨d, hd, hp, hb⟩ : ∃ d, GadgetEnv.find candidate "gLoop3Step" = some d ∧
      d.params = HoareLoop3StepCall.params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      HoareLoop3StepCall.params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using! congrArg (List.map GExpr.lit) he
  rw [elab_call_idM candidate aenv (G + 44) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env


#verify_clean instantiated_lower
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareLoop3A2Call
