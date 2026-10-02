import FormalRV.Examples.GE2021Readout.PreparationSource

/-! Bind the first caller coordinate frame to the saved preparation implementation. -/
namespace FormalRV.Examples.GE2021Readout.PreparationSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem normalized (epoch : Nat) : NormalizedExecution.operations SurgerySource.env
    (operations (SurgerySource.bindings 0) [] epoch) =
      localOps.map (ClockTranslation.operation SurgerySource.env epoch) := by
  simp only [operations, trip, allocation_template, plus_template, batch_template]
  simp [trip, templates, NormalizedExecution.operations, OperandNormalization.operation,
    RegisterOffset.operation, RegisterOffset.site, RegisterOffset.band,
    PayloadNormalization.operation, PayloadNormalization.kind,
    instantiateOp, literalBindings, substOp, substIdx, nexpr_eval, Time.toNs,
    SurgerySource.bindings, SurgerySource.scope, SurgerySource.env,
    localOps, count, SurgeryLeaf.op, SurgeryLeaf.anc, ClockTranslation.operation,
    List.range_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

#verify_clean normalized
end FormalRV.Examples.GE2021Readout.PreparationSource
