import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedCertificate
import FormalRV.QParamSpecSys.CanonicalVerifiedClock
import FormalRV.QParamSpecSys.ClockInstructionInvariants

/-! Scale audit: import the saved 109389-operation component and reuse its strict physical
certificate at every later epoch. This does not rebuild its memory proof, assert a new
source compilation theorem, or turn the component into a complete paper workload.
-/
namespace FormalRV.Audit.SystemPaperInputs.Surface25CanonicalEpoch

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (ops)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

noncomputable def atEpoch (delta : Nat) := CanonicalVerifiedClock.certificate
  Surface25RepeatedCertificate.certificate.physical.execution.region delta

theorem exact_operations (delta : Nat) :
    (atEpoch delta).ops = (ops 21).map (ClockTranslation.operation program.env delta) :=
  (CanonicalVerifiedClock.exact_operations _ delta).trans
    (congrArg (List.map (ClockTranslation.operation program.env delta))
      (StructuredResources.region_ops Surface25RepeatedCertificate.certificate.physical.execution))

theorem operation_count (delta : Nat) : (atEpoch delta).ops.length = 109389 := by
  rw [exact_operations, List.length_map, Surface25RepeatedSource.operation_count]

theorem exact_peak (delta : Nat) : (atEpoch delta).ledger.peak = 1133 :=
  (CanonicalVerifiedClock.exact_peak _ delta).trans Surface25RepeatedCertificate.physical_peak

theorem exact_finish (delta : Nat) :
    TextResourceAudit.completionNs timing program.env (atEpoch delta).ops = 4455675 + delta := by
  have nonempty : ops 21 ≠ [] := by
    intro empty
    have count := Surface25RepeatedSource.operation_count 21
    rw [empty] at count
    contradiction
  exact (CanonicalVerifiedClock.completion _ delta nonempty).trans
    (congrArg (· + delta) Surface25RepeatedCertificate.physical_finish)

theorem every_schedule (delta : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 625 body)
    (same : ProgramResourceBounds.SameInstructions (atEpoch delta).ops candidate.ops) :
    Surface25ParsedSpec.lower.qubits ≤ candidate.ledger.peak ∧
      Surface25ParsedSpec.lower.runtimeNs ≤
        TextResourceAudit.completionNs timing program.env candidate.ops := by
  rw [exact_operations] at same
  exact Surface25RepeatedCertificate.every_schedule candidate
    ((ClockInstructionInvariants.same_instructions _ _ _ _).mp same)

theorem services (delta : Nat) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env (atEpoch delta).ops) time ≤
        MachineContract.capacity supply axis :=
  VerifiedResources.services_fit (atEpoch delta) axis time

#verify_clean atEpoch
#verify_clean exact_operations
#verify_clean operation_count
#verify_clean exact_peak
#verify_clean exact_finish
#verify_clean every_schedule
#verify_clean services

end FormalRV.Audit.SystemPaperInputs.Surface25CanonicalEpoch
