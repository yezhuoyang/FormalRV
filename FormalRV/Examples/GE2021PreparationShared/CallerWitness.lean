import FormalRV.Examples.GE2021PreparationShared.CallerServices
import FormalRV.Examples.GE2021PreparationShared.CallerOwnership
import FormalRV.QParamSpecSys.Closed.ClosedSourceRegistry
import FormalRV.QParamSpecSys.SourceAssembly.SourceServiceCompletion

/-! Preserve the exact file witness when composing the saved caller. Completion is
derived from its source layout and six reservations, without executing either callee. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerWitness
open FormalRV.System.SysProg QParamSpecSys Materialize
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

theorem spans : SourceServiceCompletion.SpansClosed RelocationInput.program.gadgets [] := by
  have closed : RelocationInput.program.gadgets.all
      (fun gadget ↦ exprClosed [] gadget.span.value) = true := by decide +kernel
  intro locals name args gadget found arity arguments
  exact BindingExtension.closed (BindingExtension.empty _)
    (List.all_eq_true.mp closed gadget (List.mem_of_find?_eq_some found))

theorem ends : ∀ group ∈ CallerSource.block.groups,
    group.reservation.finishNs ≤ 22792727 := by
  intro group member
  have mapped : group.reservation ∈
      CallerSource.block.groups.map GadgetServices.CertifiedGroup.reservation :=
    List.mem_map.mpr ⟨group, member, rfl⟩
  rw [CallerServices.exact_reservations] at mapped
  have bounded : CallerServices.reservations.all
      (fun reservation ↦ decide (reservation.finishNs ≤ 22792727)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp bounded group.reservation mapped)

theorem completion : ∃ fuel, SourceCompletion.check Input.timing
    RelocationInput.program.gadgets [] RelocationInput.fields fuel [] [] 0
      RelocationInput.program.body 22792727 = true := by
  obtain ⟨depth, proved⟩ := SourceServiceCompletion.completion spans CallerSource.block.layout
  exact ⟨depth, proved depth (Nat.le_refl _) 22792727 ends⟩

noncomputable def block : SourceServices.Block Input.timing RelocationInput.program.gadgets
    RelocationInput.program.witness RelocationInput.fields (VerifiedResources.factoryDemand [])
    [] [] 0 RelocationInput.program.body :=
  SourceEnvironmentLayout.block (ClosedSourceRegistry.block CallerSource.block)
    (BindingExtension.empty RelocationInput.program.witness) []
    (BindingExtension.empty RelocationInput.program.witness)
    (ClosedSourceRegistry.closed CallerSource.block) completion.choose 22792727
    completion.choose_spec

theorem admitted : ReservationAdmission.fits block.groups
    (MachineContract.capacity Input.supply) = true := by
  change ReservationAdmission.fits (SourceEnvironmentGroups.groups _ _) _ = true
  rw [SourceEnvironmentGroups.groups_fit]
  exact CallerServices.admitted

noncomputable def memory : CallMemory.Certificate Input.timing RelocationInput.program.env
    block.actions [] :=
  ClosedOperationEnvironment.memory env RelocationInput.program.env CallerOwnership.certificate
    (SourceEnvironmentLayout.actions_closed CallerSource.block.layout)

noncomputable def completed : SourceCompletion.Certificate Input.timing RelocationInput.fields
    RelocationInput.program 22792727 where
  fuel := completion.choose
  accepted := SourceCompletionExtension.preserve
    (BindingExtension.empty RelocationInput.program.witness)
    (BindingExtension.empty RelocationInput.program.witness) completion.choose_spec

#verify_clean spans
#verify_clean ends
#verify_clean completion
#verify_clean block
#verify_clean admitted
#verify_clean memory
#verify_clean completed
end FormalRV.Examples.GE2021PreparationShared.CallerWitness
