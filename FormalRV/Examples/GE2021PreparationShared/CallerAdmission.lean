import FormalRV.Examples.GE2021PreparationShared.CallerWitness

/-! Attach caller ownership and all service reservations to the canonical source
admission certificate. Physical execution, protocol and universal lower bounds are separate. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerAdmission
open FormalRV.System.SysProg QParamSpecSys
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

theorem memory_bound : CallerOwnership.certificate.final.peak ≤ 1358 := by
  obtain ⟨final, ran, bounded, _, _⟩ := CallerOwnership.bounded_and_released
  have same := Option.some.inj (CallerOwnership.certificate.executed.symm.trans ran)
  rw [same]
  exact bounded

theorem returned_released : CallerOwnership.certificate.final.outside.live = [] := by
  obtain ⟨final, ran, _, released, _⟩ := CallerOwnership.bounded_and_released
  have same := Option.some.inj (CallerOwnership.certificate.executed.symm.trans ran)
  rw [same]
  exact released

noncomputable def certificate : SourceServices.Certificate Input.timing
    (VerifiedResources.factoryDemand []) RelocationInput.fields Input.supply
    RelocationInput.program where
  block := CallerWitness.block
  declarations := by decide +kernel
  source := CallerWitness.block.layout.expands
  accepted := CallerWitness.admitted
  totals := RelocationInput.program.totals.get (by rfl)
  totalsBound := by rfl
  totalsClosed := by rfl
  budget := ⟨1358, 22792727⟩
  budgetBound := RelocationInput.program_budget
  memory := CallerWitness.memory
  memoryCapacity := memory_bound.trans (by decide : 1358 ≤ Input.supply.qubits)
  memoryBudget := memory_bound

#verify_clean memory_bound
#verify_clean returned_released
#verify_clean certificate
end FormalRV.Examples.GE2021PreparationShared.CallerAdmission
