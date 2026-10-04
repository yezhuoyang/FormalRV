import FormalRV.QParamSpecSys.Composition.ExecutionComposition
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion
import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership
import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Source-level conclusions retain every mandatory companion of text resource admission.
An admitted primitive trace alone does not justify whole-call reservations or encapsulation.
-/
namespace FormalRV.QParamSpecSys.ComposedSourceResources
open FormalRV.QParamSys.Parser
set_option autoImplicit false

/-- Bind physical execution, named budgets, whole-call ownership, and recursive reservations. -/
structure Certificate (machine fields : List (String × Nat)) (file : SysFile) where
  resources : TextResourceAudit.ScheduledCertificate machine fields file
  completion : SourceCompletion.Certificate resources.timing fields file resources.budget.runtimeNs
  ownership : SourceOwnership.Certificate resources.timing file
  services : SourceServices.Certificate resources.timing
    (VerifiedResources.factoryDemand resources.factories) fields resources.supply file

/-- The final source conclusion retains the declared machine at every physical instant. -/
theorem physical_services_fit {machine fields : List (String × Nat)} {file : SysFile}
    (certificate : Certificate machine fields file) (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight certificate.resources.timing file.env axis
      (extra := VerifiedResources.factoryDemand certificate.resources.factories))
      (MachineContract.traceWindows certificate.resources.timing file.env
        certificate.resources.execution.region.ops) time ≤
      MachineContract.capacity certificate.resources.supply axis :=
  VerifiedResources.services_fit certificate.resources.execution.region axis time

/-- Whole-call service reservations also fit, including gaps in a callee's physical activity. -/
theorem reserved_services_fit {machine fields : List (String × Nat)} {file : SysFile}
    (certificate : Certificate machine fields file) (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load certificate.services.block.groups axis time ≤
      MachineContract.capacity certificate.resources.supply axis :=
  certificate.services.services_fit axis time

/-- The constructed schedule satisfies the authored qubit/time budget and machine qubit limit. -/
theorem upper_bounds {machine fields : List (String × Nat)} {file : SysFile}
    (certificate : Certificate machine fields file) :
    certificate.resources.execution.region.ledger.peak ≤ certificate.resources.budget.qubits ∧
      TextResourceAudit.completionNs certificate.resources.timing file.env
        certificate.resources.execution.region.ops ≤ certificate.resources.budget.runtimeNs ∧
      certificate.resources.execution.region.ledger.peak ≤ certificate.resources.supply.qubits :=
  TextResourceAudit.scheduled_matches_bounds (certificate := certificate.resources) ⟨rfl, rfl⟩

/-- Nested returns and loop events must finish too, even when no primitive ends at the return. -/
theorem source_events_finish {machine fields : List (String × Nat)} {file : SysFile}
    (certificate : Certificate machine fields file) {finish : Nat}
    (event : SourceCompletion.Event certificate.resources.timing file.gadgets file.witness
      [] 0 file.body finish) : finish ≤ certificate.resources.budget.runtimeNs :=
  certificate.completion.all_events_finish event

#verify_clean physical_services_fit
#verify_clean reserved_services_fit
#verify_clean upper_bounds
#verify_clean source_events_finish
end FormalRV.QParamSpecSys.ComposedSourceResources
