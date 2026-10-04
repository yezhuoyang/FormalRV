import FormalRV.Examples.GE2021PreparationShared.WholeMemory
import FormalRV.Examples.GE2021PreparationShared.WholeServices
import FormalRV.Examples.GE2021PreparationShared.WholeProtocol
import FormalRV.QParamSpecSys.SourceAssembly.SourceServiceCompletion
import FormalRV.QParamSpecSys.Closed.ClosedSourceRegistry
import FormalRV.QParamSpecSys.Closed.ClosedProgramEnvironment

/-! Bind the saved closed preparation to the file's actual `witness n=17`.
The parameter is unused in this fragment, but its declared environment cannot
be silently replaced by an empty one. Every transport below is proved. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeWitness
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "spans"
theorem spans : SourceServiceCompletion.SpansClosed Input.program.gadgets [] := by
  have literal : Input.program.gadgets.all (fun g ↦ g.span.value == .lit 353800) = true := by decide +kernel
  intro locals name args gadget found arity arguments
  have selected := List.mem_of_find?_eq_some found
  have value : gadget.span.value = .lit 353800 := by
    simpa using List.all_eq_true.mp literal gadget selected
  rw [value]
  rfl

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "ends"
theorem ends : ∀ group ∈ (WholeSource.block [] (by rfl)).groups,
    group.reservation.finishNs ≤ 11396320 := by
  intro group member
  rw [WholeServices.exact_groups] at member
  obtain ⟨phase, selected, inside⟩ := List.mem_flatten.mp member
  rcases List.mem_cons.mp selected with rfl | selected
  · exact ((ReservationAdmission.parentFits_sound WholeServices.allocation_admitted).2.1 group inside).2.trans (by decide : 36800 ≤ 11396320)
  rcases List.mem_cons.mp selected with rfl | selected
  · exact ((ReservationAdmission.parentFits_sound WholeServices.encoder_admitted).2.1 group inside).2.trans (by decide : 1735720 ≤ 11396320)
  rcases List.mem_cons.mp selected with rfl | selected
  · exact (WholeServices.maintenance_contained group inside).2
  have equal := List.mem_singleton.mp selected
  subst phase
  exact ((ReservationAdmission.parentFits_sound WholeServices.release_admitted).2.1 group inside).2

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "completion"
theorem completion : ∃ fuel, SourceCompletion.check Input.timing Input.program.gadgets []
    (PlacementContract.fields []) fuel [] [] 0 Input.program.body 11396320 = true := by
  obtain ⟨depth, proved⟩ := SourceServiceCompletion.completion spans (WholeSource.block [] (by rfl)).layout
  exact ⟨depth, proved depth (Nat.le_refl _) 11396320 ends⟩

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "block"
noncomputable def block : SourceServices.Block Input.timing Input.program.gadgets Input.program.witness
    (PlacementContract.fields []) (VerifiedResources.factoryDemand []) [] [] 0 Input.program.body :=
  SourceEnvironmentLayout.block
    (ClosedSourceRegistry.block (WholeSource.block [] (by rfl)))
    (BindingExtension.empty Input.program.witness) [] (BindingExtension.empty Input.program.witness)
    (ClosedSourceRegistry.closed (WholeSource.block [] (by rfl)))
    completion.choose 11396320 completion.choose_spec

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "admitted"
theorem admitted : ReservationAdmission.fits block.groups (MachineContract.capacity Input.supply) = true := by
  change ReservationAdmission.fits (SourceEnvironmentGroups.groups _ _) _ = true
  rw [SourceEnvironmentGroups.groups_fit]
  exact WholeServices.admitted

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "exact_ops"
theorem exact_ops : block.groups.flatMap GadgetServices.CertifiedGroup.ops = WholeSource.operations :=
  (SourceEnvironmentGroups.groups_ops _ _).trans (WholeSource.exact_ops [] (by rfl))

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "memory"
noncomputable def memory : CallMemory.Certificate Input.timing Input.program.env block.actions [] :=
  ClosedOperationEnvironment.memory env Input.program.env WholeMemory.certificate
    (SourceEnvironmentLayout.actions_closed (WholeSource.block [] (by rfl)).layout)

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "completed"
noncomputable def completed : SourceCompletion.Certificate Input.timing (PlacementContract.fields [])
    Input.program 11396320 where
  fuel := completion.choose
  accepted := SourceCompletionExtension.preserve
    (BindingExtension.empty Input.program.witness) (BindingExtension.empty Input.program.witness)
    completion.choose_spec

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "closed"
theorem closed : WholeSource.operations.all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed (WholeSource.source [] (by rfl))

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "protocol"
theorem protocol : ∃ after,
    Protocol.run Input.timing Input.program.env WholeSource.operations (Protocol.initial []) = some after ∧
      Protocol.complete after = true := by
  obtain ⟨after, ran, complete⟩ := WholeProtocol.execution
  have moved := ClosedProgramEnvironment.protocol Input.timing env Input.program.env
    WholeSource.operations closed (Protocol.initial [])
  exact ⟨after, moved.trans ran, complete⟩

run_cmd Lean.Elab.Command.liftIO <| IO.FS.writeFile "compiler/_scratch/resource-review/whole-witness-progress.txt" "upper"
theorem upper : TextResourceAudit.completionNs Input.timing Input.program.env WholeSource.operations ≤ 11396320 := by
  rw [ClosedProgramEnvironment.completion Input.timing env Input.program.env WholeSource.operations closed]
  exact WholeServices.upper

#verify_clean spans
#verify_clean ends
#verify_clean completion
#verify_clean block
#verify_clean admitted
#verify_clean exact_ops
#verify_clean memory
#verify_clean completed
#verify_clean closed
#verify_clean protocol
#verify_clean upper
end FormalRV.Examples.GE2021PreparationShared.WholeWitness
