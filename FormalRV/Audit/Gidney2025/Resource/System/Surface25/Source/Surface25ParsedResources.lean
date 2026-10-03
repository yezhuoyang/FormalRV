import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25SourceNormalization
import FormalRV.QParamSpecSys.OperandNormalizationAdmission

/-! The canonical physical resource certificate now executes the arithmetic-retaining trace
of the actual parsed repeated source. Source expansion, execution, every machine service, SSA
and lower/upper bounds refer to that identical trace. Opaque call reservations and parsed
register bounds remain additional obligations for the final VM source certificate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25ParsedResources
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (ops file)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

noncomputable def execution (n : Nat) : ExecutionComposition.Certificate timing program.env
    (ops n) (Lifetimes.initial (VerifiedResources.dataInputs 625)) (Protocol.initial []) 1133 where
  memoryAfter := Surface25RepeatedMemory.ledger n
  protocolAfter := Surface25RepeatedProtocol.history n
  lifetime := by
    rw [OperandNormalizationAdmission.memory_run, Surface25SourceNormalization.iterations]
    exact Surface25RepeatedMemory.lifetime n
  protocol := by
    rw [OperandNormalizationAdmission.protocol_run, Surface25SourceNormalization.iterations]
    exact Surface25RepeatedProtocol.run n
  peakBound := (Surface25RepeatedResources.execution n).peakBound

noncomputable def region (n : Nat) : VerifiedResources.Certificate timing program.env supply
    factories 625 (Materialize.asProgram (ops n)) := ExecutionComposition.verified (execution n)
  (by rw [← OperandNormalizationAdmission.supported, Surface25SourceNormalization.iterations]
      exact Surface25RepeatedStatic.supported n)
  (by rw [← OperandNormalizationAdmission.factories, Surface25SourceNormalization.iterations]
      exact Surface25RepeatedStatic.factory_contracts n)
  (Surface25RepeatedResources.returned n) (Surface25RepeatedProtocol.complete n)
  (by rw [OperandNormalizationAdmission.capacity, Surface25SourceNormalization.iterations]
      exact Surface25RepeatedServices.machine_check n)

theorem source (n : Nat) : Materialize.Expands file.gadgets file.witness [] [] 0
    (Surface25RepeatedSource.program n) (region n).ops := Surface25RepeatedSource.source n

theorem parsed_source : Materialize.Expands file.gadgets file.witness [] [] 0 file.body
    (region 21).ops := Surface25RepeatedSource.parsed_source

theorem exact_peak (n : Nat) : (region n).ledger.peak = if n = 0 then 625 else 1133 :=
  Surface25RepeatedMemory.exact_peak n

theorem upper (n : Nat) : (region n).ledger.peak ≤ 1133 ∧
    TextResourceAudit.completionNs timing program.env (region n).ops ≤ 212175 * n := by
  refine ⟨(execution n).peakBound, ?_⟩
  change TextResourceAudit.completionNs timing program.env (ops n) ≤ _
  rw [OperandNormalizationAdmission.completion, Surface25SourceNormalization.iterations]
  exact Surface25RepeatedServices.deadline n

theorem ssa (n : Nat) : WholeTraceSSA.check program.env (region n).ops = true := by
  apply OperandNormalization.ssa
  change WholeTraceSSA.check program.env ((ops n).map _) = true
  rw [Surface25SourceNormalization.iterations]
  exact Surface25RepeatedStatic.ssa n

theorem all_work (n : Nat) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env factories axis (ops n) =
      ProgramResourceBounds.work timing program.env factories axis Surface25Trace.ops * n := by
  rw [OperandNormalization.work, Surface25SourceNormalization.iterations]
  exact Surface25RepeatedLowerBounds.all_work n axis

theorem any_supply (n : Nat) {alternative : MachineContract.Supply} {peak : Nat}
    {candidate : List SysOp} (same : ProgramResourceBounds.SameInstructions (ops n) candidate)
    (accepted : MachineContract.check timing program.env alternative peak candidate
      (VerifiedResources.factoryDemand factories) = true) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env factories axis Surface25Trace.ops * n ≤
      MachineContract.capacity alternative axis *
        TextResourceAudit.completionNs timing program.env candidate := by
  rw [← all_work]
  exact ServiceWorkReuse.every_machine_schedule same accepted axis

theorem every_schedule (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions (ops n) candidate.ops) :
    625 ≤ candidate.ledger.peak ∧
      189000 * n ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have area := any_supply n same candidate.capacity .routing
  rw [Surface25LowerBounds.routing_work] at area
  change 3024000 * n ≤ 16 * _ at area
  omega

theorem lower_domain_nonempty (n : Nat) : 625 ≤ (region n).ledger.peak ∧
    189000 * n ≤ TextResourceAudit.completionNs timing program.env (region n).ops :=
  every_schedule n (region n) (List.Perm.refl _)

theorem all_services (n : Nat) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env (region n).ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit (region n) axis time

theorem every_prefix (n : Nat) {front rest : List SysOp}
    (partition : ops n = front ++ rest) : ∃ middle,
    Lifetimes.run timing program.env front (Lifetimes.initial (VerifiedResources.dataInputs 625)) =
      some middle ∧ middle.live.length ≤ 1133 := by
  have full := (execution n).lifetime
  change Lifetimes.run timing program.env (ops n)
    (Lifetimes.initial (VerifiedResources.dataInputs 625)) =
      some (Surface25RepeatedMemory.ledger n) at full
  rw [partition] at full
  have split := full
  rw [Lifetimes.run_append] at split
  obtain ⟨middle, ran, _⟩ := Option.bind_eq_some_iff.mp split
  exact ⟨middle, ran, (Lifetimes.prefix_live_le_final_peak
    (Lifetimes.initial_live_le_peak _) ran full).trans (execution n).peakBound⟩

#verify_clean execution
#verify_clean region
#verify_clean source
#verify_clean parsed_source
#verify_clean exact_peak
#verify_clean upper
#verify_clean ssa
#verify_clean all_work
#verify_clean any_supply
#verify_clean every_schedule
#verify_clean lower_domain_nonempty
#verify_clean all_services
#verify_clean every_prefix
end FormalRV.Audit.SystemPaperInputs.Surface25ParsedResources
