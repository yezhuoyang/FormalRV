import FormalRV.QParamSpecSys.Execution.ChronologicalMerge
import FormalRV.QParamSpecSys.SourceAssembly.ComposedSourceResources
import FormalRV.QParamSpecSys.Composition.ExecutionIterations
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.IdleMaintenance.Composition
open QParamSpecSys FormalRV.System.SysProg FormalRV.QParamSys.Parser
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_def program from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
sys_contract_fields machine "machine"
  from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
sys_contract_fields fields "spec"
  from "FormalRV/Examples/IdleMaintenance/parallel_nested.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machine).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace raw := Materialize.materialize 4096 program.witness program.gadgets program.body
sys_trace leftOps := Materialize.materialize 4096 program.witness program.gadgets
  (.call "maintain" [.lit 0, .lit 0, .lit 0] ⟨.lit 0, .ns⟩)
sys_trace rightOps := Materialize.materialize 4096 program.witness program.gadgets
  (.call "maintain" [.lit 4, .lit 4, .lit 4] ⟨.lit 0, .ns⟩)
sys_trace ops := some (CallLifetimeContract.ordered program.env raw)

def dataKeys (base : Nat) : List Lifetimes.Key :=
  (List.range 4).map (fun i ↦ (.data, base + i))
def quantumKeys (base : Nat) : List Lifetimes.Key :=
  dataKeys base ++ (List.range 4).map (fun i ↦ (.anc, base + i))
def recordKeys (base : Nat) : List Protocol.RecordKey :=
  (List.range 4).map (fun i ↦ (.syndrome, base + i))
def leftInitial := Lifetimes.initial (dataKeys 0)
def rightInitial := Lifetimes.initial (dataKeys 4)
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs 8)

/-- A local round's checked transformer is the only leaf proof used by sequential composition. -/
def localContract (trace : List SysOp) (memory : Lifetimes.Ledger) (protocol : Protocol.State)
    (accepted : (do
      let memoryAfter ← Lifetimes.run timing program.env trace memory
      let protocolAfter ← Protocol.run timing program.env trace protocol
      if memoryAfter.peak ≤ 5 then some (memoryAfter, protocolAfter) else none).isSome = true) :
    ExecutionComposition.Certificate timing program.env trace memory protocol 5 := by
  cases lifetime : Lifetimes.run timing program.env trace memory with
  | none => simp [lifetime] at accepted
  | some memoryAfter =>
    cases protocolRun : Protocol.run timing program.env trace protocol with
    | none => simp [lifetime, protocolRun] at accepted
    | some protocolAfter =>
      have bound : memoryAfter.peak ≤ 5 := by simpa [lifetime, protocolRun] using accepted
      exact ⟨memoryAfter, protocolAfter, lifetime, protocolRun, bound⟩

def leftFirst := localContract (leftOps.take 19) leftInitial (Protocol.initial [])
  (by decide +kernel)
def leftSecond := localContract (leftOps.drop 19) leftFirst.memoryAfter leftFirst.protocolAfter
  (by decide +kernel)
def left : ExecutionComposition.Certificate timing program.env leftOps leftInitial
    (Protocol.initial []) 5 := by
  let body (i : Nat) := if i = 0 then leftOps.take 19 else leftOps.drop 19
  let memory : Nat → Lifetimes.Ledger
    | 0 => leftInitial | 1 => leftFirst.memoryAfter | _ => leftSecond.memoryAfter
  let protocol : Nat → Protocol.State
    | 0 => Protocol.initial [] | 1 => leftFirst.protocolAfter | _ => leftSecond.protocolAfter
  let callee (i : Nat) (h : i < 2) :
      ExecutionComposition.Certificate timing program.env (body i) (memory i) (protocol i) 5 := by
    match i with
    | 0 => exact leftFirst
    | 1 => exact leftSecond
    | k + 2 => omega
  have memoryOut : ∀ i h, (callee i h).memoryAfter = memory (i + 1) := by
    intro i h
    match i with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => omega
  have protocolOut : ∀ i h, (callee i h).protocolAfter = protocol (i + 1) := by
    intro i h
    match i with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => omega
  have exactTrace : (List.range 2).flatMap body = leftOps := by
    change leftOps.take 19 ++ (leftOps.drop 19 ++ []) = leftOps
    simp only [List.append_nil, List.take_append_drop]
  have constructed := ExecutionIterations.iterations body memory protocol
    (by decide +kernel) 2 callee memoryOut protocolOut
  refine ⟨leftSecond.memoryAfter, leftSecond.protocolAfter, ?_, ?_, leftSecond.peakBound⟩
  · obtain ⟨result, memoryFinal, _⟩ := constructed
    have ran := result.lifetime
    rw [memoryFinal] at ran
    rw [exactTrace] at ran
    exact ran
  · obtain ⟨result, _, protocolFinal⟩ := constructed
    have ran := result.protocol
    rw [protocolFinal] at ran
    rw [exactTrace] at ran
    exact ran

def rightFirst := localContract (rightOps.take 19) rightInitial (Protocol.initial [])
  (by decide +kernel)
def rightSecond := localContract (rightOps.drop 19) rightFirst.memoryAfter rightFirst.protocolAfter
  (by decide +kernel)
def right : ExecutionComposition.Certificate timing program.env rightOps rightInitial
    (Protocol.initial []) 5 := by
  have joined := ExecutionComposition.sequential rightFirst rightSecond
  simpa only [List.take_append_drop] using joined

theorem complete_source : raw = leftOps ++ rightOps := by decide +kernel

theorem source_weave : LifetimeInterleaving.Weave leftOps rightOps ops := by
  have exactMerge : ops = ChronologicalMerge.merge program.env leftOps rightOps := by
    delta leftOps rightOps ops
    simp +decide only [ChronologicalMerge.merge, List.merge]
  rw [exactMerge]
  exact ChronologicalMerge.weave program.env leftOps rightOps

/-- The parent never supplies a globally checked lifetime or protocol trace. -/
theorem composed_execution :
    ∃ result : ExecutionComposition.Certificate timing program.env ops globalInitial
      (Protocol.initial []) 10,
      result.memoryAfter.live.Perm (left.memoryAfter.live ++ right.memoryAfter.live) ∧
      result.protocolAfter.records.Perm
        (left.protocolAfter.records ++ right.protocolAfter.records) ∧
      result.protocolAfter.routes.Perm
        (left.protocolAfter.routes ++ right.protocolAfter.routes) := by
  apply ExecutionComposition.parallel left right
    (leftQ := quantumKeys 0) (rightQ := quantumKeys 4)
    (leftC := recordKeys 0) (rightC := recordKeys 4)
  · unfold List.Disjoint; decide +kernel
  · unfold List.Disjoint; decide +kernel
  · exact source_weave
  · unfold LifetimeInterleaving.covers; decide +kernel
  · unfold LifetimeInterleaving.covers; decide +kernel
  · unfold LifetimeInterleaving.within; decide +kernel
  · unfold LifetimeInterleaving.within; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold ProtocolInterleaving.Covers; decide +kernel
  · unfold ProtocolInterleaving.Covers; decide +kernel
  · unfold ProtocolInterleaving.Within; decide +kernel
  · unfold ProtocolInterleaving.Within; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The composed proof reaches the canonical all-machine resource certificate. -/
theorem canonical_resource_certificate : Nonempty
    (VerifiedResources.Certificate timing program.env supply factories 8
      (Materialize.asProgram ops)) := by
  obtain ⟨result, memory, records, routes⟩ := composed_execution
  have closed : VerifiedResources.closed result.memoryAfter = true := by
    unfold VerifiedResources.closed
    rw [memory.all_eq]
    decide +kernel
  have complete : Protocol.complete result.protocolAfter = true := by
    unfold Protocol.complete
    rw [records.all_eq]
    decide +kernel
  exact ⟨ExecutionComposition.verified result (by decide +kernel) (by decide +kernel)
    closed complete (by decide +kernel)⟩


sys_order order := [
  0, 38, 1, 39, 2, 40, 3, 41, 4, 42, 5, 43, 6, 44, 7, 45,
  8, 9, 46, 47, 10, 48, 11, 49, 12, 50, 13, 51, 14, 52, 15, 53,
  16, 54, 17, 18, 55, 56, 19, 57, 20, 58, 21, 59, 22, 60, 23, 61,
  24, 62, 25, 63, 26, 64, 27, 28, 65, 66, 29, 67, 30, 68, 31, 69,
  32, 70, 33, 71, 34, 72, 35, 73, 36, 37, 74, 75]
def schedule := (IndexedSchedule.read program.env raw order).get (by decide +kernel)
theorem selected_source : ops = IndexedSchedule.select raw schedule.order := by decide +kernel

def budget := (AuthoredResourceSpec.readBudget fields).get (by decide +kernel)
def totals := program.totals.get (by decide +kernel)

/-- The constructed execution proves the actual text budget on its explicitly bound machine. -/
theorem composed_text_certificate_exact :
    ∃ certificate : TextResourceAudit.ScheduledCertificate machine fields program,
      certificate.timing = timing ∧ certificate.supply = supply ∧
      certificate.factories = factories ∧ certificate.budget = budget := by
  obtain ⟨result, memory, records, routes⟩ := composed_execution
  have closed : VerifiedResources.closed result.memoryAfter = true := by
    unfold VerifiedResources.closed
    rw [memory.all_eq]
    decide +kernel
  have complete : Protocol.complete result.protocolAfter = true := by
    unfold Protocol.complete
    rw [records.all_eq]
    decide +kernel
  let region := ExecutionComposition.verified result (by decide +kernel) (by decide +kernel)
    closed complete (by decide +kernel : MachineContract.check timing program.env supply 10 ops
      (VerifiedResources.factoryDemand factories) = true)
  let fileExecution : ScheduledResources.FileCertificate timing supply factories program := {
    totals := totals
    declared := by decide +kernel
    parameterPoint := by decide +kernel
    widthsClosed := by decide +kernel
    timingDeclared := by decide +kernel
    fuel := 4096
    raw := raw
    materialized := by decide +kernel
    schedule := schedule
    orderPreserved := by decide +kernel
    region := by simpa only [← selected_source] using region
    bounds := by decide +kernel }
  refine ⟨⟨timing, supply, factories, budget, by decide +kernel, by decide +kernel,
    by decide +kernel, fileExecution, ?_⟩, rfl, rfl, rfl, rfl⟩
  change decide (result.memoryAfter.peak ≤ budget.qubits) &&
    (MachineContract.traceWindows timing program.env ops).all
      (fun window ↦ decide (window.2.1 ≤ budget.runtimeNs)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨result.peakBound, by decide +kernel⟩

theorem composed_text_certificate :
    Nonempty (TextResourceAudit.ScheduledCertificate machine fields program) := by
  obtain ⟨certificate, _⟩ := composed_text_certificate_exact
  exact ⟨certificate⟩

/-- Whole-call exclusion and every recursive budget remain mandatory companions. -/
theorem source_companions :
    Nonempty (SourceCompletion.Certificate timing fields program 23400) ∧
    Nonempty (SourceOwnership.Certificate timing program) ∧
    Nonempty (SourceServices.Certificate timing (VerifiedResources.factoryDemand factories)
      fields supply program) := by
  refine ⟨⟨⟨4096, by decide +kernel⟩⟩, ?_, ?_⟩
  · exact ⟨(SourceOwnership.certify 4096 timing program).get (by decide +kernel)⟩
  · exact ⟨(SourceServices.certify 4096 timing (VerifiedResources.factoryDemand factories)
      fields supply program).get (by decide +kernel)⟩

/-- The final conclusion includes all source companions, not just physical admission. -/
theorem complete_source_certificate :
    Nonempty (ComposedSourceResources.Certificate machine fields program) := by
  obtain ⟨resource, timingBound, supplyBound, factoryBound, budgetBound⟩ :=
    composed_text_certificate_exact
  obtain ⟨⟨completion⟩, ⟨ownership⟩, ⟨services⟩⟩ := source_companions
  refine ⟨⟨resource, ?_, ?_, ?_⟩⟩
  · simpa only [timingBound, budgetBound] using completion
  · simpa only [timingBound] using ownership
  · simpa only [timingBound, supplyBound, factoryBound] using services

#verify_clean composed_text_certificate_exact
#verify_clean complete_source_certificate
#verify_clean selected_source
#verify_clean composed_text_certificate
#verify_clean source_companions

#verify_clean left
#verify_clean right
#verify_clean complete_source
#verify_clean source_weave
#verify_clean composed_execution
#verify_clean canonical_resource_certificate
end FormalRV.Examples.IdleMaintenance.Composition
