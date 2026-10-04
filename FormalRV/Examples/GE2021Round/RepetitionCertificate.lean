import FormalRV.Examples.GE2021Round.RepetitionAdmission
import FormalRV.Examples.GE2021Round.RepetitionCompletion
import FormalRV.Examples.GE2021Round.RepetitionOwnership
import FormalRV.QParamSpecSys.Commands.VMResources

/-! Full canonical VM resource admission for every positive count of the real distance-27
extraction component and its sized decoder. Both bounds concern the same parsed source.
This component theorem does not claim a complete readout or whole-paper resource theorem. -/
namespace FormalRV.Examples.GE2021Round.RepetitionCertificate
open FormalRV.System.SysProg QParamSpecSys Resource
open RepetitionSource (file ops)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

noncomputable def physical (n : Nat) (positive : 0 < n) :
    ProgramResourceBounds.Certificate RepetitionInput.machineFields (RepetitionInput.fields n)
      (file n) where
  timing := timing
  supply := supply
  factories := []
  budget := ⟨1358, RepetitionServices.finish n⟩
  machine := RepetitionParsedResources.machine_bound n
  factorySpecs := by simp
  budgetSpec := RepetitionBounds.written_budget n
  execution := RepetitionFile.certificate n positive
  accepted := RepetitionFile.budget n positive

noncomputable def source (n : Nat) (positive : 0 < n) : VMResources.SourceObligations timing
    supply [] (RepetitionInput.fields n) (file n) (RepetitionServices.finish n) :=
  ⟨RepetitionOwnership.certificate n, RepetitionAdmission.admission n positive,
    RepetitionCompletion.certificate n positive⟩

noncomputable def certificate (n : Nat) (positive : 0 < n) :
    VMResources.Certificate RepetitionInput.machineFields (RepetitionInput.fields n) (file n) :=
  ⟨physical n positive, source n positive⟩

theorem same_source (n : Nat) (positive : 0 < n) :
    (certificate n positive).source.services.block.groups.flatMap
      GadgetServices.CertifiedGroup.ops = (certificate n positive).physical.execution.ops :=
  (certificate n positive).same_source

theorem reserved_peak (n : Nat) (positive : 0 < n) :
    (certificate n positive).source.services.memory.final.peak = 1358 :=
  RepetitionAdmission.peak n positive

theorem authored_qubits (n : Nat) (positive : 0 < n) :
    max (certificate n positive).physical.execution.region.ledger.peak
      (certificate n positive).source.services.memory.final.peak ≤ 1358 :=
  (certificate n positive).qubits

theorem authored_time (n : Nat) (positive : 0 < n) :
    TextResourceAudit.completionNs timing (file n).env (ops n) ≤
      RepetitionServices.finish n := by
  have bounded := (ProgramResourceBounds.upper_bounds (physical n positive)).2
  rw [StructuredResources.region_ops] at bounded
  exact (TextResourceAudit.completion_le_iff _ _ _ _).mpr bounded

theorem all_services (n : Nat) (positive : 0 < n) (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load (source n positive).services.block.groups axis time ≤
      MachineContract.capacity supply axis := (source n positive).reserved_services axis time

theorem all_returns (n : Nat) (positive : 0 < n) {finish : Nat}
    (event : SourceCompletion.Event timing (file n).gadgets (file n).witness [] 0
      (file n).body finish) : finish ≤ RepetitionServices.finish n :=
  (source n positive).call_returns event

theorem every_schedule (n : Nat) {body : SysProg}
    (candidate : VerifiedResources.Certificate timing (file n).env supply [] 729 body)
    (same : ProgramResourceBounds.SameInstructions (ops n) candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      351000 * n ≤ TextResourceAudit.completionNs timing (file n).env candidate.ops :=
  RepetitionParsedResources.lower n candidate same

theorem lower_domain_nonempty (n : Nat) (positive : 0 < n) :
    729 ≤ (certificate n positive).physical.execution.region.ledger.peak ∧
      351000 * n ≤ TextResourceAudit.completionNs timing (file n).env
        (certificate n positive).physical.execution.region.ops := by
  apply every_schedule n (certificate n positive).physical.execution.region
  rw [StructuredResources.region_ops]
  exact List.Perm.refl _

theorem global_ssa (n : Nat) (positive : 0 < n) :
    WholeTraceSSA.check (file n).env (certificate n positive).physical.execution.ops = true :=
  RepetitionParsedResources.ssa n positive

noncomputable def parsed : VMResources.Certificate RepetitionInput.machineFields
    (RepetitionInput.fields 27) RepetitionInput.caller := certificate 27 (by omega)

#verify_clean physical
#verify_clean source
#verify_clean certificate
#verify_clean same_source
#verify_clean reserved_peak
#verify_clean authored_qubits
#verify_clean authored_time
#verify_clean all_services
#verify_clean all_returns
#verify_clean every_schedule
#verify_clean lower_domain_nonempty
#verify_clean global_ssa
#verify_clean parsed
end FormalRV.Examples.GE2021Round.RepetitionCertificate
