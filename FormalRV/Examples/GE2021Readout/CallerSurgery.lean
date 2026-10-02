import FormalRV.Examples.GE2021Readout.CallerPreparation

/-! Reuse the surgery implementation in the actual caller's data, ancilla and record frame.
The proof checks the fixed primitive template once; the 27-round loop remains structural. -/
namespace FormalRV.Examples.GE2021Readout.CallerSurgery
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option Elab.async false

def data (values : String → Nat) := (values "rv_database" + values "pBase" +
  values "numMults" % 2 * (values "wBase" - values "pBase") + values "i") * 729
def record (values : String → Nat) := values "rv_recbase" + values "i"*54

def physical (data ancilla record epoch : Nat) :=
  ((SurgeryIterations.operations 27).map (RegisterOffset.operation Resource.program.env
    (LeafTemplate.qDelta data ancilla) (fun _ ↦ record))).map
      (ClockTranslation.operation Resource.program.env (epoch+3240))

theorem round_normalized (globals locals : Bindings) (epoch round : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    let values := envOf (locals ++ globals)
    NormalizedExecution.operations Resource.program.env
      (SurgeryExpansion.roundOps globals locals epoch round) =
      ((SurgeryLeaf.operations round).map (RegisterOffset.operation Resource.program.env
        (LeafTemplate.qDelta (data values) (CallerPreparation.ancilla values))
        (fun _ ↦ record values))).map
          (ClockTranslation.operation Resource.program.env (epoch+round*9800+3240)) := by
  dsimp only
  have inner : ParameterScope.Supplies SurgerySource.scope
      ((("rv_s", round) :: locals) ++ globals) :=
    SourceLoopFamily.restrict (ScopeBindings.push supplied "rv_s" round)
      (by intro name member
          simp only [SurgerySource.scope, CallerSource.scope, List.mem_cons, List.mem_singleton]
            at member ⊢
          tauto)
  have each (op : SysOp) (member : op ∈ SurgerySource.templates) :=
    InstantiationNormalization.instantiated ((("rv_s", round) :: locals) ++ globals)
      Resource.program.env (epoch+round*9800) op
      (ParameterScope.every_operation_payload
        (List.all_eq_true.mp SurgerySource.scope_checked op member) inner)
  change (SurgerySource.templates.map
    (fun op ↦ InstantiationNormalization.operation Resource.program.env
      (instantiateOp ((("rv_s", round) :: locals) ++ globals) (epoch+round*9800) op))) = _
  rw [List.map_congr_left each]
  simp [SurgerySource.templates, SurgeryLeaf.operations, SurgeryLeaf.op, SurgeryLeaf.anc,
    SurgeryLeaf.data, SurgeryLeaf.dataRange, SurgeryLeaf.measure,
    InstantiationNormalization.operation, OperandNormalization.operation,
    PayloadNormalization.operation, PayloadNormalization.kind, RegisterOffset.operation,
    RegisterOffset.site, RegisterOffset.band, ClockTranslation.operation, data, record,
    CallerPreparation.ancilla, LeafTemplate.qDelta, envOf, nexpr_eval, Time.toNs,
    List.range_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  omega

theorem normalized (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    let values := envOf (locals ++ globals)
    NormalizedExecution.operations Resource.program.env
      (SurgeryExpansion.operations globals locals epoch) =
      physical (data values) (CallerPreparation.ancilla values) (record values) epoch := by
  dsimp only
  unfold SurgeryExpansion.operations physical SurgeryIterations.operations
  simp only [NormalizedExecution.operations, List.map_flatMap]
  apply List.flatMap_congr
  intro round _
  rw [show ((SurgeryExpansion.roundOps globals locals epoch round).map
      (OperandNormalization.operation Resource.program.env)).map
        (PayloadNormalization.operation Resource.program.env) = _ from
    round_normalized globals locals epoch round supplied]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro op _
  rw [show SurgerySource.env = Resource.program.env from rfl]
  rw [FrameArithmetic.register_clock, FrameArithmetic.clock_add]
  exact congrArg (fun time ↦ ClockTranslation.operation Resource.program.env time
    (RegisterOffset.operation Resource.program.env
      (LeafTemplate.qDelta (data (envOf (locals ++ globals)))
        (CallerPreparation.ancilla (envOf (locals ++ globals))))
      (fun _ ↦ record (envOf (locals ++ globals))) op))
    (show epoch+round*9800+3240 = 9800*round+(epoch+3240) by omega)

#verify_clean round_normalized
#verify_clean normalized
end FormalRV.Examples.GE2021Readout.CallerSurgery
