import FormalRV.Examples.GE2021PreparationShared.WholeOwnership
import FormalRV.Examples.GE2021PreparationShared.WholeAdmission
import FormalRV.QParamSpecSys.Commands.VMResources

/-! All canonical source obligations are discharged together. This is the source
half of VM admission, not the remaining physical opcode/declaration package. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeSourceCertificate
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false

noncomputable def obligations : VMResources.SourceObligations Input.timing Input.supply []
    (PlacementContract.fields []) Input.program 11396320 where
  ownership := WholeOwnership.certificate
  services := WholeAdmission.services
  completion := WholeWitness.completed

theorem reservations (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load obligations.services.block.groups axis time ≤
      MachineContract.capacity Input.supply axis := obligations.reserved_services axis time

theorem call_returns (finish : Nat)
    (event : SourceCompletion.Event Input.timing Input.program.gadgets Input.program.witness
      [] 0 Input.program.body finish) : finish ≤ 11396320 := obligations.call_returns event

theorem quantum_exclusion : obligations.ownership.regions.Pairwise (fun a b ↦
    SourceOwnership.interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  obligations.quantum_exclusion

#verify_clean obligations
#verify_clean reservations
#verify_clean call_returns
#verify_clean quantum_exclusion
end FormalRV.Examples.GE2021PreparationShared.WholeSourceCertificate
