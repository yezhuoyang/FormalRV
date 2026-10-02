import FormalRV.Examples.GE2021PreparationShared.PlacementProtocol
import FormalRV.Examples.GE2021PreparationShared.AncillaMachine

/-! Upper windows and compulsory work of every placed extraction. Lower bounds quantify
over all admitted retimings/reorderings, independently of the concrete upper schedule.
Capacity premises retain all six service axes; changing bandwidth changes the lower bound. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementResources
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round MachineContract
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem upper (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    (PlacementContract.storage globals data ancilla syndrome epoch separate).ledger.peak = 1358 ∧
      ∀ op ∈ PlacementTemplate.ops globals data ancilla syndrome epoch,
        op.startAt.toNs (envOf globals) + opHoldNsAt Input.timing (envOf globals) op.kind ≤ epoch + 353800 := by
  refine ⟨PlacementContract.peak globals data ancilla syndrome epoch separate, ?_⟩
  have windows := (PlacementContract.storage globals data ancilla syndrome epoch separate).windows
  rw [PublicProtocolCoordinates.ordered (PlacementProtocol.run globals data ancilla syndrome epoch separate)]
    at windows
  intro op member
  exact (of_decide_eq_true (List.all_eq_true.mp windows op member)).2

theorem work (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) (axis : Axis) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] axis
      (PlacementTemplate.ops globals data ancilla syndrome epoch) =
        ProgramResourceBounds.work Resource.timing Resource.program.env [] axis LeafInput.leafOps := by
  rw [ServiceWorkTransport.image
    (ClosedOperationEnvironment.images Resource.program.env (envOf globals)
      (PlacementTemplate.ops globals data ancilla syndrome epoch)
      (PlacementContract.closed globals data ancilla syndrome epoch)) axis]
  rw [OperandNormalization.work, PlacementTemplate.normalized, PlacementTemplate.reference,
    ServiceWorkTransport.shift]
  unfold PlacementTemplate.relocated
  exact ResourceTransport.work _ _ _ (PlacementBounds.images data ancilla syndrome separate) axis

theorem routing_work (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    ProgramResourceBounds.work Input.timing (envOf globals) [] .routing
      (PlacementTemplate.ops globals data ancilla syndrome epoch) = 4212000 := by
  rw [work globals data ancilla syndrome epoch separate]
  exact (AncillaBoundary.compulsory_work .routing).symm.trans AncillaMachine.routing_work

/-- This is sensitive to the supplied routing bandwidth, without a new gadget proof. -/
theorem lower (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) (supply : Supply) (candidate : List SysOp) (peak : Nat)
    (same : ProgramResourceBounds.SameInstructions
      (PlacementTemplate.ops globals data ancilla syndrome epoch) candidate)
    (admitted : MachineContract.check Input.timing (envOf globals) supply peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    4212000 ≤ capacity supply .routing * TextResourceAudit.completionNs Input.timing (envOf globals) candidate := by
  have bound := ServiceWorkReuse.every_machine_schedule same admitted .routing
  rw [routing_work globals data ancilla syndrome epoch separate] at bound
  exact bound

/-- Admission of each public envelope depends on every service capacity, not just gates. -/
theorem services (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) (supply : Supply)
    (fits : ∀ axis, PlacementContract.profile.capacity axis ≤ capacity supply axis)
    (axis : Axis) (time : Nat) :
    Laws.loadAt (weight Input.timing (envOf globals) axis (extra := VerifiedResources.factoryDemand []))
      (traceWindows Input.timing (envOf globals) (PlacementTemplate.ops globals data ancilla syndrome epoch))
      time ≤ capacity supply axis := by
  have bound := GadgetServices.check_load_bound (PlacementContract.services globals data ancilla syndrome epoch separate)
    axis time
  apply bound.trans
  change (if epoch ≤ time ∧ time < epoch + 353800 then PlacementContract.profile.capacity axis else 0) ≤ _
  split
  · exact fits axis
  · exact Nat.zero_le _

#verify_clean upper
#verify_clean work
#verify_clean routing_work
#verify_clean lower
#verify_clean services
end FormalRV.Examples.GE2021PreparationShared.PlacementResources
