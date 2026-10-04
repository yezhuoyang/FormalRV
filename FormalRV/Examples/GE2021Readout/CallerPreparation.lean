import FormalRV.Examples.GE2021Readout.CallerSource
import FormalRV.QParamSpecSys.Normalization.InstantiationNormalization

/-! Transport the saved allocation/preparation block to any actual caller frame. Its
quantum workspace is explicit; the caller need not re-run the preparation interpreter. -/
namespace FormalRV.Examples.GE2021Readout.CallerPreparation
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
set_option Elab.async false

def ancilla (values : String → Nat) :=
  values "rv_pabase" + values "i" * (values "dataBlocks"*19656+19711)

def physical (base epoch : Nat) := (PreparationSource.localOps.map
  (RegisterOffset.operation Resource.program.env (LeafTemplate.qDelta 0 base)
    (fun _ ↦ 0))).map (ClockTranslation.operation Resource.program.env epoch)

theorem normalized (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies PreparationSource.scope (locals ++ globals)) :
    NormalizedExecution.operations Resource.program.env
      (PreparationSource.operations globals locals epoch) =
      physical (ancilla (envOf (locals ++ globals))) epoch := by
  have allocationClosed := ParameterScope.every_operation_payload
    PreparationSource.allocation_closed supplied
  have plusClosed (j : Nat) := ParameterScope.every_operation_payload
    PreparationSource.plus_closed (ScopeBindings.push supplied "rv_plus" j)
  have batchClosed (j : Nat) := ParameterScope.every_operation_payload
    PreparationSource.batch_closed (ScopeBindings.push supplied "rv_prepare_batch" j)
  have allocated := InstantiationNormalization.instantiated (locals ++ globals)
    Resource.program.env epoch PreparationSource.allocationOp allocationClosed
  have plus (j : Nat) := InstantiationNormalization.instantiated
    ((("rv_plus", j) :: locals) ++ globals) Resource.program.env (epoch+j*40)
      PreparationSource.plusOp (plusClosed j)
  have batch (j : Nat) := InstantiationNormalization.instantiated
    ((("rv_prepare_batch", j) :: locals) ++ globals) Resource.program.env (epoch+j*400)
      PreparationSource.batchOp (batchClosed j)
  rw [NormalizedExecution.operations, List.map_map]
  change (PreparationSource.operations globals locals epoch).map
    (InstantiationNormalization.operation Resource.program.env) = _
  simp only [PreparationSource.operations, PreparationSource.trip,
    List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, allocated, plus, batch]
  simp [physical, PreparationSource.allocation_template, PreparationSource.plus_template,
    PreparationSource.batch_template, PreparationSource.templates,
    InstantiationNormalization.operation, OperandNormalization.operation,
    RegisterOffset.operation, RegisterOffset.site, RegisterOffset.band,
    PayloadNormalization.operation, PayloadNormalization.kind, ClockTranslation.operation,
    PreparationSource.localOps, PreparationSource.count, SurgeryLeaf.op, SurgeryLeaf.anc,
    LeafTemplate.qDelta, ancilla, envOf, nexpr_eval, Time.toNs,
    List.range_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  omega

#verify_clean normalized
end FormalRV.Examples.GE2021Readout.CallerPreparation
