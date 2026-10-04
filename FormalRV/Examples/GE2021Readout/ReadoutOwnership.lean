import FormalRV.Examples.GE2021Readout.CallerOwnership
import FormalRV.Examples.GE2021Readout.ReadoutReturns
import FormalRV.QParamSpecSys.SourceChecks.OwnershipCall

/-! Whole-call quantum exclusion of the complete readout. Primitive phases reuse saved
service intervals; nested extraction loops use the bounded ownership composition rules. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutOwnership
open FormalRV.System.SysProg QParamSpecSys Materialize SourceOwnership
open GE2021Round ExtractionOwnership
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false


noncomputable def primitive {globals locals : Bindings} {stack : List String} {epoch : Nat}
    {program : SysProg} {ops : List SysOp} {parent : GadgetServices.Reservation}
    (source : Expands Input.program.gadgets globals locals stack epoch program ops)
    (plain : PrimitiveSourceAssembly.noCalls program = true)
    (saved : GadgetServices.check Input.timing Resource.program.env
      (VerifiedResources.factoryDemand []) parent ops = true) :
    Box globals locals stack epoch program parent.startNs parent.finishNs :=
  BoundedOwnership.primitive source plain (by
    rw [IdentityTransport.service_check OperandNormalization.identity Input.timing []
      (ClosedOperationEnvironment.images Resource.program.env (envOf globals) ops
        (SourceEnvironmentLayout.expanded_closed source))]
    exact saved)


noncomputable def preparation (i : Nat) : Box Input.program.witness (ReadoutServices.locals i) ["readout"]
    (ReadoutServices.epoch i) PreparationSource.preparation (ReadoutServices.epoch i)
      (ReadoutServices.epoch i+3240) := by
  let part := primitive (PreparationSource.source _ _ (ReadoutServices.epoch i) ["readout"]
    (ReadoutServices.preparation_scope i)) (by rfl)
    (CallerServicePhases.preparation _ _ _ (ReadoutServices.preparation_scope i)).accepted
  exact BoundedOwnership.widen part _ _ (by change _ ≤ 0+_; omega)
    (by change 3240+_ ≤ _; omega)


noncomputable def surgery (i : Nat) : Box Input.program.witness (ReadoutServices.locals i) ["readout"]
    (ReadoutServices.epoch i) SurgerySource.loop (ReadoutServices.epoch i+3240)
      (ReadoutServices.epoch i+267840) := by
  let part := primitive (CallerSource.surgery_source _ _ (ReadoutServices.epoch i) ["readout"]
    (ReadoutLower.root_iteration_scope i)) (by rfl)
    (CallerServicePhases.surgery _ _ _ (ReadoutLower.root_iteration_scope i)).accepted
  exact BoundedOwnership.widen part _ _ (by change _ ≤ 0+_; omega)
    (by change 264600+_ ≤ _; omega)


theorem active_scope (i : Nat) : ParameterScope.Supplies ActiveExtractionSource.scope
    (ReadoutServices.locals i ++ Input.program.witness) :=
  SourceLoopFamily.restrict (ReadoutLower.root_iteration_scope i) (by
    intro name member
    simp only [ActiveExtractionSource.scope, CallerSource.scope, List.mem_cons] at member ⊢
    tauto)

noncomputable def activePart (i : Nat) : Box Input.program.witness (ReadoutServices.locals i) ["readout"]
    (ReadoutServices.epoch i) ActiveExtractionSource.loop (ReadoutServices.epoch i+267840)
      (ReadoutServices.epoch i+9820440) :=
  ExtractionOwnership.active Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) ["readout"] (by rfl) (active_scope i)

def maintenanceEnd (i : Nat) := ReadoutServices.epoch i+
  CallerMaintenanceServices.slots Input.program.witness (ReadoutServices.locals i)*9660600+9820440


noncomputable def tail (i : Nat) (legal : i < 3) :
    Box Input.program.witness (ReadoutServices.locals i) ["readout"] (ReadoutServices.epoch i)
      FinalizationSource.body (maintenanceEnd i) (ReadoutServices.epoch i+38929315) := by
  have source := CallerFinalization.source Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) ["readout"] (ReadoutLower.root_iteration_scope i)
  have closed := SourceEnvironmentLayout.expanded_closed source
  have limits : ∀ window ∈ MachineContract.traceWindows Input.timing Input.program.env
      (ReadoutServices.tailOps i), maintenanceEnd i ≤ window.1 ∧
        window.2.1 ≤ ReadoutServices.epoch i+38929315 := by
    rw [ClosedEnvironmentResources.windows Resource.program.env Input.program.env
      Input.timing (ReadoutServices.tailOps i) closed]
    intro window member
    obtain ⟨op, inside, rfl⟩ := List.mem_map.mp member
    let group := PrimitiveServiceGroups.group Input.timing Resource.program.env
      (VerifiedResources.factoryDemand []) op
    have inTail : group ∈ ReadoutServices.tailGroups i := List.mem_map.mpr ⟨op, inside, rfl⟩
    have inPhases : group ∈ ReadoutServices.phases i := List.mem_append_right _ inTail
    have ordered := ReadoutServices.ordered i legal
    change (_ ++ ReadoutServices.tailGroups i).Pairwise _ at ordered
    have before := (List.pairwise_append.mp ordered).2.2
      (CallerMaintenanceServices.group _ _ (ReadoutServices.epoch i)
        (ReadoutLower.root_iteration_scope i))
      (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) group inTail
    exact ⟨before, (ReadoutServices.contained i legal group inPhases).2⟩
  refine ⟨⟨(ReadoutServices.tailOps i).map (PrimitiveOwnershipBounds.actual Input.timing
    Input.program.env), PrimitiveOwnershipBounds.expose source (by rfl),
    PrimitiveOwnershipBounds.safe _ _ _⟩, ?_⟩
  intro region member
  obtain ⟨op, inside, rfl⟩ := List.mem_map.mp member
  have bound := limits _ (List.mem_map.mpr ⟨op, inside, rfl⟩)
  exact ⟨bound.1, Nat.le_add_right _ _, bound.2⟩


noncomputable def iteration (i : Nat) (legal : i < 3) :
    Box Input.program.witness (ReadoutServices.locals i) ["readout"] (ReadoutServices.epoch i)
      PreparationSource.iteration (ReadoutServices.epoch i) (ReadoutServices.epoch i+38929315) := by
  have supplied := ReadoutLower.root_iteration_scope i
  let maintenance := CallerOwnership.maintenance Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) ["readout"] (by rfl) supplied
  have slots : CallerMaintenanceServices.slots Input.program.witness
      (ReadoutServices.locals i) ≤ 3 := by
    have same := ReadoutCompletion.slots i legal
    change CallerMaintenanceServices.slots Input.program.witness (ReadoutServices.locals i) =
      (if i = 1 then 3 else 2) at same
    rw [same]
    split <;> omega
  have endFits : maintenanceEnd i ≤ ReadoutServices.epoch i+38929315 := by
    unfold maintenanceEnd
    omega
  let last := BoundedOwnership.widen
    (BoundedOwnership.sequence maintenance (tail i legal) (Nat.le_refl _))
    (ReadoutServices.epoch i+9820440) (ReadoutServices.epoch i+38929315)
    (by unfold maintenanceEnd; omega)
    (by change max (maintenanceEnd i) _ ≤ _; omega)
  let active := activePart i
  let afterSurgery := BoundedOwnership.widen
    (BoundedOwnership.sequence active last (Nat.le_refl _))
    (ReadoutServices.epoch i+267840) (ReadoutServices.epoch i+38929315)
    (by omega) (by omega)
  let rest := BoundedOwnership.widen
    (BoundedOwnership.sequence (surgery i) afterSurgery (Nat.le_refl _))
    (ReadoutServices.epoch i+3240) (ReadoutServices.epoch i+38929315)
    (by omega) (by omega)
  let joined := BoundedOwnership.widen
    (BoundedOwnership.sequence (preparation i) rest (Nat.le_refl _))
    (ReadoutServices.epoch i) (ReadoutServices.epoch i+38929315)
    (by omega) (by omega)
  refine ⟨⟨joined.ownership.regions, ?_, joined.ownership.safe⟩, joined.bounds⟩
  rw [CallerSource.iteration_shape]
  exact OwnershipCall.append_three (preparation i).ownership.source rest.ownership.source


noncomputable def body : Box Input.program.witness ReadoutAssembly.locals ["readout"] 0
    Input.readout.body 0 116787945 := by
  rw [ReadoutAssembly.shape]
  apply BoundedOwnership.loop 0 3 38929315 0 116787945
    (fun i ↦ i*38929315) (fun i ↦ i*38929315+38929315) rfl
    (by simpa only [nexpr_eval, Nat.sub_zero] using
      ReadoutAssembly.root_coordinates.2.1) ReadoutAssembly.root_coordinates.2.2
  · intro i legal
    simpa only [Nat.zero_add] using iteration i legal
  · intro i j earlier _; omega
  · intro i legal; constructor <;> omega


noncomputable def certificate : SourceOwnership.Certificate Input.timing Input.program :=
  OwnershipCall.close (gadget := Input.readout) (by rfl) ReadoutAssembly.root_source body.ownership

#verify_clean primitive
#verify_clean preparation
#verify_clean surgery
#verify_clean active_scope
#verify_clean activePart
#verify_clean tail
#verify_clean iteration
#verify_clean body
#verify_clean certificate
end FormalRV.Examples.GE2021Readout.ReadoutOwnership
