import FormalRV.Examples.DeliveryPorts.Resources
import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds

namespace FormalRV.Examples.DeliveryPorts
open FormalRV.QParamSpecSys FormalRV.System.SysProg

abbrev allocationIndex : Fin TParallel.raw.length := ⟨0, by decide⟩
abbrev deliveryIndex : Fin TParallel.raw.length := ⟨1, by decide⟩

/-- Actual allocation and first delivery share an output qubit; timestamps do not form the edge. -/
theorem preparation_path : SourceScheduleBounds.Path TParallel.program.env TParallel.raw
    [allocationIndex, deliveryIndex] := by
  apply SourceScheduleBounds.Path.cons
  · refine ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  · exact .single deliveryIndex

/-- Every legal source retiming must prepare the qubits before the first factory delivery. -/
theorem parallel_lower
    (schedule : SourceScheduleBounds.Retiming TParallel.program.env TParallel.raw)
    {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run TParallel.timing TParallel.program.env
      schedule.ops before = some after) :
    1500 ≤ TextResourceAudit.completionNs TParallel.timing TParallel.program.env schedule.ops := by
  have lower := SourceScheduleBounds.path_lower schedule legal preparation_path
  have cost : SourceScheduleBounds.cost TParallel.timing TParallel.program.env TParallel.raw
      [allocationIndex, deliveryIndex] = 1500 := by decide +kernel
  rwa [cost] at lower

/-- The two-factory concrete schedule attains the source-causal lower bound. -/
theorem parallel_optimal
    (schedule : SourceScheduleBounds.Retiming TParallel.program.env TParallel.raw)
    {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run TParallel.timing TParallel.program.env
      schedule.ops before = some after) :
    TextResourceAudit.completionNs TParallel.timing TParallel.program.env TParallel.ops ≤
      TextResourceAudit.completionNs TParallel.timing TParallel.program.env schedule.ops := by
  have actual : TextResourceAudit.completionNs TParallel.timing TParallel.program.env
      TParallel.ops = 1500 := by decide +kernel
  rw [actual]
  exact parallel_lower schedule legal

/-- Factory capacity constrains arbitrary independently certified schedules of the batch. -/
theorem factory_work_floor {supply : MachineContract.Supply} {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate TSerial.timing TSerial.program.env
      supply TSerial.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions TSerial.ops candidate.ops) :
    1000 ≤ supply.factories *
      TextResourceAudit.completionNs TSerial.timing TSerial.program.env candidate.ops := by
  have lower := ProgramResourceBounds.every_schedule_work_floor TSerial.ops candidate same
    .factories
    (TextResourceAudit.completionNs TSerial.timing TSerial.program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have work : ProgramResourceBounds.work TSerial.timing TSerial.program.env
      TSerial.factories .factories TSerial.ops = 1000 := by decide +kernel
  rwa [work] at lower

theorem symbolic_coefficient_orientation :
    Compile.AllocationExtent.normalizedFits (.mul (.lit 6) (.var "rounds"))
      (.mul (.var "rounds") (.lit 6)) = true := by decide +kernel

#verify_clean symbolic_coefficient_orientation
#verify_clean preparation_path
#verify_clean parallel_lower
#verify_clean parallel_optimal
#verify_clean factory_work_floor

end FormalRV.Examples.DeliveryPorts
