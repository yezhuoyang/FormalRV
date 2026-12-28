import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyInstantiatedVent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyChannel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyWorkAdmission
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyFootprint
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyTargetDensity
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.State.HoareLoop3BodyInputExact
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Lowering.HoareLoop3BodyCondition
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyCallees

/-!
# The step row bound to an actual QParam call

This module binds the step's consumed row to an actual QParam call. `instantiated_lower` lowers the
body at literal substitution, and `call_lower` shows that the parsed call `.call "gLoop3Step" args
.idM` at any caller arguments evaluating to the formals, lowers to the step's lowered command.
Literal substitution and the caller's environment use the maintained elaborator.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyCall

open FormalRV.Core FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open HoareLoop3BodyLowering (body body_shape command)
open HoareLoop3BodyCallCost (substitution)
open HoareLoop3BodyInstantiatedLeaves
  (copy_lower product_lower table_lower subtract_lower readout_lower
  release_lower back_lower)
open HoareLoop3BodyInstantiatedVent (vent_lower)
open HoareLoop3BodyFamily (row)
open HoareLoop3StepValue (fuel)
open HoareLoop3State (state)
open ResourceProof (gDefs gGadgets)

theorem instantiated_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt gGadgets aenv (G + 44) env (body.substE (substitution v))).toBaseCom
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
    (elabAt gGadgets aenv (G + 45) env (.call "gLoop3Step" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v aenv) := by
  obtain ⟨d, hd, hp, hb⟩ : ∃ d, GadgetEnv.find gGadgets "gLoop3Step" = some d ∧
      d.params = HoareLoop3StepCall.params ∧ d.body = body := ⟨_, rfl, rfl, rfl⟩
  have hl : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      HoareLoop3StepCall.params.map (fun s ↦ .lit (v s)) := by
    simpa only [List.map_map] using! congrArg (List.map GExpr.lit) he
  rw [elab_call_idM gGadgets aenv (G + 44) env hd args rfl, hp, hb, hl]
  exact instantiated_lower G v aenv env


#verify_clean instantiated_lower
#verify_clean call_lower

end FormalRV.Audit.Gidney2025.HoareLoop3BodyCall
