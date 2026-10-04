import FormalRV.Examples.GE2021Readout.PreparationExecution
import FormalRV.Examples.GE2021Readout.SurgeryExecution
import FormalRV.QParamSpecSys.CallExecution.ReadyExecutionComposition

/-! Pass the actual prepared allocation to the saved 27-round surgery execution. -/
namespace FormalRV.Examples.GE2021Readout.PreparationExecution
open FormalRV.System.SysProg QParamSpecSys Materialize Lifetimes ClosedExecutionEpoch
open PreparationSource
open SurgerySource (env bindings)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 300000
set_option Elab.async false

/-- No assumption of pre-existing surgery ancillas: the actual preparation creates them. -/
theorem through_surgery (epoch : Nat) (memory : Ledger) (protocol : Protocol.State)
    (before : ReadyBoundary inputs epoch 82 memory protocol)
    (fresh : ∀ record ∈ protocol.records, record.key.1 ≠ .c) :
    Expands Input.program.gadgets (bindings 0) [] [] epoch (.seq preparation SurgerySource.loop)
      (PreparationSource.operations (bindings 0) [] epoch ++
        SurgeryExpansion.operations (bindings 0) [] epoch) ∧
    ∃ result : ExecutionComposition.Certificate Input.timing env
        (PreparationSource.operations (bindings 0) [] epoch ++
          SurgeryExpansion.operations (bindings 0) [] epoch) memory protocol 82,
      ReadyBoundary SurgeryLeaf.inputs (epoch + 267840) 82
        result.memoryAfter result.protocolAfter ∧
      result.protocolAfter.records.length = protocol.records.length + 54 := by
  obtain ⟨prefixSource, prepared, ready, records⟩ := from_ready epoch memory protocol before
  obtain ⟨surgerySource, surgery, returned, count⟩ := SurgeryExecution.from_ready epoch
    prepared.memoryAfter prepared.protocolAfter ready (by
      intro record member
      exact fresh record (records ▸ member))
  obtain ⟨result, ready, retained⟩ :=
    ReadyExecutionComposition.sequential prepared surgery returned
  refine ⟨.seq prefixSource surgerySource, result, ready, ?_⟩
  exact (congrArg List.length retained).trans
    (count.trans (congrArg (fun rs : List Protocol.Record ↦ rs.length + 54) records))

#verify_clean through_surgery
end FormalRV.Examples.GE2021Readout.PreparationExecution
