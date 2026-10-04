import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.Public.PublicBoundaryClock
import FormalRV.QParamSpecSys.CallContracts.SourceServicesClock
import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates
import FormalRV.QParamSpecSys.CallContracts.CallProofOperations

/-! A complete public gadget certificate can be reused at any later source offset.
All immediate child calls stay opaque. The proof transports saved certificates;
it neither expands a new trace nor runs a resource checker on the implementation.
-/
namespace FormalRV.QParamSpecSys.PublicGadgetClock
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals locals : Bindings}
  {fields : List (String × Nat)} {factories : List VerifiedResources.FactoryFootprint}
  {active : List String} {offset : Nat}
  {name : String} {args : List IdxExpr} {time : Time} {gadget : SysGadget}
  (saved : Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
    (SourceCompletion.arguments globals locals gadget args) (name :: active)
    (SourceCompletion.start globals locals offset time) gadget.body)

noncomputable def child (delta : Nat) :
    Block timing gadgets globals fields (VerifiedResources.factoryDemand factories)
      (SourceCompletion.arguments globals locals gadget args) (name :: active)
      (SourceCompletion.start globals locals (offset + delta) time) gadget.body where
  groups := (SourceServicesClock.block saved delta).groups
  actions := (SourceServicesClock.block saved delta).actions
  layout := by
    rw [SourceServicesClock.start_shift]
    exact (SourceServicesClock.block saved delta).layout
  registry := (SourceServicesClock.block saved delta).registry

theorem operations (delta : Nat) :
    (child saved delta).groups.flatMap CertifiedGroup.ops =
      (saved.groups.flatMap CertifiedGroup.ops).map
        (ClockTranslation.operation (envOf globals) delta) := by
  simp only [child, SourceServicesClock.block, List.flatMap_map, ClockTranslation.group,
    List.map_flatMap]

noncomputable def resources (contract : SymbolicCallContract.Contract saved) (delta : Nat) :
    SymbolicCallContract.Contract (child saved delta) := by
  let moved := CallProofOperations.transport (LocalContractClock.shift contract.proof delta)
    ((child saved delta).groups.flatMap CertifiedGroup.ops) (operations saved delta)
  refine ⟨⟨CallContractCoordinates.interval moved.storage _ _ ?_ ?_, moved.memory,
    moved.memoryBound, moved.physicalBound, moved.returns⟩, contract.profile, contract.named, ?_⟩
  · exact SourceServicesClock.start_shift globals locals offset delta time
  · rw [SourceServicesClock.start_shift, Nat.add_right_comm]
  · change ReservationAdmission.parentFits
      (saved.groups.map (ClockTranslation.group delta)) _ = true
    have shifted := (ReservationAdmissionClock.parent_fits delta saved.groups
      ⟨SourceCompletion.start globals locals offset time,
        SourceCompletion.start globals locals offset time +
          SourceCompletion.span globals locals gadget args, contract.profile⟩).trans contract.admitted
    simpa only [ClockTranslation.reservation, SourceServicesClock.start_shift,
      Nat.add_right_comm] using shifted

theorem summary (contract : SymbolicCallContract.Contract saved) (delta : Nat) :
    memorySummary (resources saved contract delta).proof.storage
      (resources saved contract delta).proof.memory =
      ClockTranslation.frameSummary delta
        (memorySummary contract.proof.storage contract.proof.memory) := by
  let moved := CallProofOperations.transport (LocalContractClock.shift contract.proof delta)
    ((child saved delta).groups.flatMap CertifiedGroup.ops) (operations saved delta)
  have aligned : memorySummary (resources saved contract delta).proof.storage
      (resources saved contract delta).proof.memory = memorySummary moved.storage moved.memory := by
    simp only [resources, moved, memorySummary, CallContractCoordinates.interval,
      SourceServicesClock.start_shift, Nat.add_right_comm]
  rw [aligned, CallProofOperations.summary]
  exact LocalContractClock.summary contract.proof.storage contract.proof.memory delta

/-- Complete transport for no-record-input gadgets. Borrowed and returned qubits,
pending/decoded outputs, nested calls and all six service capacities remain explicit. -/
noncomputable def certificate {publicSpecs : List (String × GadgetInterfaceSpec.Declaration)}
    (contract : PublicGadgetContract.Certificate publicSpecs saved)
    (noInputs : (PublicGadgetContract.atCall contract.authored globals locals gadget args).reads = [])
    (nonempty : saved.groups.flatMap CertifiedGroup.ops ≠ []) (delta : Nat) :
    PublicGadgetContract.Certificate publicSpecs (child saved delta) where
  authored := contract.authored
  named := contract.named
  resources := resources saved contract.resources delta
  memory := by
    rw [summary]
    exact PublicBoundaryClock.memory contract.memory delta
  routing := PublicBoundaryClock.routing contract.routing delta
  protocol := by
    rw [operations, SourceServicesClock.start_shift, Nat.add_right_comm]
    exact PublicBoundaryClock.closed_protocol contract.protocol noInputs nonempty delta

#verify_clean child
#verify_clean operations
#verify_clean resources
#verify_clean summary
#verify_clean certificate
end FormalRV.QParamSpecSys.PublicGadgetClock
