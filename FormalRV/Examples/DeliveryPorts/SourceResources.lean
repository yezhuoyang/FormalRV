import FormalRV.Compile.SystemMagicResources
import FormalRV.Examples.DeliveryPorts.Resources
import FormalRV.Examples.ResourceComposition.System

/-! The actual T, CCZ and multi-logical-code artifacts discharge the generic source-to-factory
resource theorem. Work is derived from the source batch and authored factory, not a numeric
work total supplied separately to the final theorem. -/
namespace FormalRV.Examples.DeliveryPorts.SourceResources
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open VerifiedResources

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem t_batch : SystemMagicResources.check code {} TSerial.program.env tSource.body
    .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0) TSerial.ops = true := by decide +kernel

theorem ccz_batch : SystemMagicResources.check code {} CCZSerial.program.env cczSource.body
    .cczState (.lit 2) ⟨.lit 0, .lit 6⟩ (.lit 0) CCZSerial.ops = true := by decide +kernel

theorem multilogical_batch : SystemMagicResources.check ResourceComposition.System.code {}
    ResourceComposition.System.program.env
    ResourceComposition.MultiLogical.target.body .cczState (.lit 1)
      ⟨.lit 0, .lit 3⟩ (.lit 0) ResourceComposition.System.ops = true := by decide +kernel

theorem machine_variants :
    SystemMagicResources.check code {} TParallel.program.env tSource.body
      .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0) TParallel.ops = true ∧
    SystemMagicResources.check code {} TSlowPrepare.program.env tSource.body
      .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0) TSlowPrepare.ops = true ∧
    SystemMagicResources.check code {} TSlowFactory.program.env tSource.body
      .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0) TSlowFactory.ops = true := by decide +kernel

noncomputable def tFactory : FactoryFootprint :=
  (factoryFor TSerial.factories 0).get (by decide +kernel)
noncomputable def cczFactory : FactoryFootprint :=
  (factoryFor CCZSerial.factories 1).get (by decide +kernel)
noncomputable def multiFactory : FactoryFootprint :=
  (factoryFor ResourceComposition.System.factories 1).get (by decide +kernel)

theorem t_source_work : 1000 ≤ ProgramResourceBounds.work TSerial.timing TSerial.program.env
    TSerial.factories .factories TSerial.certificate.execution.region.ops := by
  have lower := SystemMagicResources.source_work_floor t_batch TSerial.certificate.execution.region
    (by decide +kernel) (factory := tFactory) (by decide +kernel) .factories
  exact lower

theorem ccz_source_work : 1000 ≤ ProgramResourceBounds.work CCZSerial.timing CCZSerial.program.env
    CCZSerial.factories .factories CCZSerial.certificate.execution.region.ops := by
  have lower := SystemMagicResources.source_work_floor ccz_batch
    CCZSerial.certificate.execution.region
    (by decide +kernel) (factory := cczFactory) (by decide +kernel) .factories
  exact lower

/-- All four nonzero internal factory services and its slot are charged from the source CCZ. -/
theorem multilogical_source_work (axis : MachineContract.Axis) :
    SystemMagicResources.factoryRate multiFactory axis * 5000 ≤
      ProgramResourceBounds.work ResourceComposition.System.timing
        ResourceComposition.System.program.env ResourceComposition.System.factories axis
        ResourceComposition.System.certificate.execution.region.ops := by
  have lower := SystemMagicResources.source_work_floor multilogical_batch
    ResourceComposition.System.certificate.execution.region
    (by decide +kernel) (factory := multiFactory) (by decide +kernel) axis
  simpa only [TranslationValidation.Environment.eval, nexpr_eval,
    Nat.one_mul] using lower

theorem source_floor_for_any_t_schedule
    (candidate : Certificate TSerial.timing TSerial.program.env supply TSerial.factories
      dataWidth program)
    (retimed : ProgramResourceBounds.SameInstructions TSerial.certificate.execution.region.ops
      candidate.ops) :
    1000 ≤ supply.factories * TextResourceAudit.completionNs TSerial.timing TSerial.program.env
      candidate.ops := by
  exact SystemMagicResources.every_schedule_floor t_batch TSerial.certificate.execution.region
    (by decide +kernel) (factory := tFactory) (by decide +kernel) candidate retimed .factories _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp le_rfl)

private def dropFirstRequest : List SysOp → List SysOp
  | [] => []
  | op :: rest => if SystemMagicResources.isRequest op then rest else op :: dropFirstRequest rest

theorem omitted_draws_rejected : SystemMagicResources.check code {} TSerial.program.env tSource.body
    .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0)
      (dropFirstRequest TSerial.ops) = false := by decide +kernel

theorem duplicate_draws_rejected :
    SystemMagicResources.check code {} TSerial.program.env tSource.body
    .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0)
      (TSerial.ops ++ (SystemMagicResources.requests TSerial.ops).take 1) = false := by decide +kernel

theorem truncated_encoded_port_rejected : SystemMagicResources.check code {}
    TSerial.program.env tSource.body .tState (.lit 2) ⟨.lit 0, .lit 2⟩ (.lit 0)
      (TSerial.ops.map fun op ↦ if SystemMagicResources.isRequest op then
        { op with qubits := op.qubits.map (fun site ↦ { site with hi := some site.idx }) }
        else op) = false := by decide +kernel

theorem zero_draws_need_no_factory : SystemMagicResources.check code {} TSerial.program.env
    (.seq (.stmt (.alloc .logical ⟨.lit 0, .lit 0⟩))
      (.stmt (.magic .tState (.lit 0) (some ⟨.lit 0, .lit 0⟩))))
    .tState (.lit 0) ⟨.lit 0, .lit 0⟩ (.lit 0) [] = true := by decide +kernel

#verify_clean t_batch
#verify_clean ccz_batch
#verify_clean multilogical_batch
#verify_clean machine_variants
#verify_clean t_source_work
#verify_clean ccz_source_work
#verify_clean multilogical_source_work
#verify_clean source_floor_for_any_t_schedule
#verify_clean omitted_draws_rejected
#verify_clean duplicate_draws_rejected
#verify_clean truncated_encoded_port_rejected
#verify_clean zero_draws_need_no_factory
end FormalRV.Examples.DeliveryPorts.SourceResources
