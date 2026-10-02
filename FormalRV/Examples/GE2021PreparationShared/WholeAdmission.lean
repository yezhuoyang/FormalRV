import FormalRV.Examples.GE2021PreparationShared.WholeWitness

/-! Canonical source-service admission for the entire preparation component.
This is not the full GE2021 Shor theorem or the complete VMResources certificate:
global physical refinement, source ownership and allocation SSA remain separate
obligations of that final packaging. No such obligation is assumed here. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeAdmission
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def budget : AuthoredResourceSpec.Budget := ⟨1457, 11500000⟩
theorem named : AuthoredResourceSpec.readBudget (PlacementContract.fields []) = some budget := by rfl

noncomputable def services : SourceServices.Certificate Input.timing (VerifiedResources.factoryDemand [])
    (PlacementContract.fields []) Input.supply Input.program where
  block := WholeWitness.block
  declarations := by decide +kernel
  source := WholeWitness.block.layout.expands
  accepted := WholeWitness.admitted
  totals := (Input.program.totals).get (by rfl)
  totalsBound := by rfl
  totalsClosed := by rfl
  budget := budget
  budgetBound := named
  memory := WholeWitness.memory
  memoryCapacity := WholeMemory.peak.trans (by decide +kernel : 1358 ≤ Input.supply.qubits)
  memoryBudget := WholeMemory.peak.trans (by decide +kernel : 1358 ≤ budget.qubits)

theorem upper : services.memory.final.peak ≤ budget.qubits ∧
    TextResourceAudit.completionNs Input.timing Input.program.env WholeSource.operations ≤ budget.runtimeNs :=
  ⟨services.memoryBudget, WholeWitness.upper.trans (by decide : 11396320 ≤ budget.runtimeNs)⟩

theorem source : Materialize.Expands Input.program.gadgets Input.program.witness [] [] 0
    Input.program.body WholeSource.operations := by
  have saved := WholeWitness.block.layout.expands
  rw [WholeWitness.exact_ops] at saved
  exact saved

theorem ssa : (ProtocolSSA.writes Input.program.env WholeSource.operations).Nodup := by
  obtain ⟨after, ran, _⟩ := WholeWitness.protocol
  exact ProtocolSSA.all_writes_unique ran (by simp [Protocol.initial])

/-- Public reservations, releases, protocol and record SSA refer to the same parsed source
and its actual witness, including completion of every source call return. -/
theorem admitted :
    AuthoredResourceSpec.machineBinds Input.machineFields Input.program Input.timing Input.supply = true ∧
    Materialize.Expands Input.program.gadgets Input.program.witness [] [] 0 Input.program.body WholeSource.operations ∧
    services.memory.final.peak ≤ 1358 ∧ services.memory.final.outside.live = [] ∧
    (∀ axis time, GadgetServices.load services.block.groups axis time ≤ MachineContract.capacity Input.supply axis) ∧
    TextResourceAudit.completionNs Input.timing Input.program.env WholeSource.operations ≤ 11396320 ∧
    (∀ finish, SourceCompletion.Event Input.timing Input.program.gadgets Input.program.witness [] 0
      Input.program.body finish → finish ≤ 11396320) ∧
    (∃ after, Protocol.run Input.timing Input.program.env WholeSource.operations (Protocol.initial []) = some after ∧
      Protocol.complete after = true) ∧
    (ProtocolSSA.writes Input.program.env WholeSource.operations).Nodup :=
  ⟨Input.machine_bound, source, WholeMemory.peak, WholeMemory.returned,
    services.services_fit, WholeWitness.upper, fun _ event ↦ WholeWitness.completed.all_events_finish event,
    WholeWitness.protocol, ssa⟩

#verify_clean named
#verify_clean services
#verify_clean upper
#verify_clean source
#verify_clean ssa
#verify_clean admitted
end FormalRV.Examples.GE2021PreparationShared.WholeAdmission
