import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! A manually calculable control for open syndrome returns. The two calls share data only
at nonoverlapping times. The general ready-boundary rule retains both pending records;
the independently constructed whole-file certificate still requires the caller's decode. -/
namespace FormalRV.Examples.GE2021Readout.OpenRoundControl
open FormalRV.System.SysProg QParamSpecSys ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.resource.phase 0

sys_contract_text resource_source_text from "FormalRV/Examples/GE2021Readout/open_round_control.sysprog"
sys_certify_scheduled_resources from "FormalRV/Examples/GE2021Readout/open_round_control.sysprog"

def inputs := VerifiedResources.dataInputs 1
sys_trace firstOps := Materialize.expand program.gadgets program.witness 64 [] [] 0
  (.call "openRound" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩)
sys_trace localOps := Materialize.expand program.gadgets program.witness 64 [] [] 0
  (.call "openRound" [.lit 1, .lit 1] ⟨.lit 0, .ns⟩)

def priorMemory : Lifetimes.Ledger := ⟨[⟨(.data, 0), 29⟩], 2, 36⟩
def priorProtocol : Protocol.State := ⟨[⟨(.syndrome, 0), 36, none⟩], [], 36⟩
def localProtocol : Protocol.State := ⟨[⟨(.syndrome, 1), 36, none⟩], [], 36⟩

theorem prior_from_source :
    Lifetimes.run timing program.env firstOps (Lifetimes.initial inputs) = some priorMemory ∧
    Protocol.run timing program.env firstOps (Protocol.initial []) = some priorProtocol := by
  decide +kernel

def saved : ExecutionComposition.Certificate timing program.env localOps
    (Lifetimes.initial inputs) (Protocol.initial []) 2 where
  memoryAfter := priorMemory
  protocolAfter := localProtocol
  lifetime := by decide +kernel
  protocol := by decide +kernel
  peakBound := by decide +kernel

theorem prior_ready : ReadyBoundary inputs 40 2 priorMemory priorProtocol := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro lease member
  have same : lease = ⟨(.data, 0), 29⟩ := List.mem_singleton.mp member
  subst lease
  decide +kernel

theorem local_ready : ReadyBoundary inputs 40 2 saved.memoryAfter saved.protocolAfter := by
  exact ⟨prior_ready.keys, prior_ready.ready, prior_ready.memoryClock, prior_ready.sane,
    prior_ready.peak, by decide +kernel⟩

theorem pending_survives_call :
    ∃ result : ExecutionComposition.Certificate timing program.env
        (localOps.map (ClockTranslation.operation program.env 40)) priorMemory priorProtocol 2,
      ReadyBoundary inputs 80 2 result.memoryAfter result.protocolAfter ∧
        result.protocolAfter.records.map Protocol.Record.key = [(.syndrome, 0), (.syndrome, 1)] ∧
        Protocol.complete result.protocolAfter = false := by
  have apart : ∀ op ∈ localOps, ProtocolHistory.RecordsSeparate program.env priorProtocol op := by
    unfold ProtocolHistory.RecordsSeparate
    decide +kernel
  obtain ⟨result, ready, output⟩ := enter_ready saved local_ready
    (by decide +kernel) 40 prior_ready apart
  refine ⟨result, ready, ?_, ?_⟩
  · rw [output]
    decide +kernel
  · rw [output]
    decide +kernel

theorem upper : TextResourceAudit.ScheduledMatches certificate 2 97 := by decide +kernel

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    1 ≤ candidate.ledger.peak ∧ 17 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  exact ProgramResourceBounds.every_schedule_operation_floor same
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
    (raw.get ⟨10, by decide +kernel⟩) (by decide +kernel)

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem written_lower : AuthoredResourceSpec.required specFields "peak_qubits_min" = some 1 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 17 := by decide +kernel

#verify_clean prior_from_source
#verify_clean saved
#verify_clean prior_ready
#verify_clean local_ready
#verify_clean pending_survives_call
#verify_clean upper
#verify_clean lower
#verify_clean realized
#verify_clean written_lower
end FormalRV.Examples.GE2021Readout.OpenRoundControl
