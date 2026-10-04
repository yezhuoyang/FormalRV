import FormalRV.Examples.GE2021PreparationShared.CallerWitness
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport

/-! Expose only the six caller phases of the actual source expansion. Large preparation
traces remain references to saved implementations; their work and deadlines are reused. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerTrace
open FormalRV.System.SysProg QParamSpecSys Materialize CallerSource
open EncoderInput (env)
open RelocatedOperations (atEpoch)
set_option autoImplicit false
set_option Elab.async false

def operations : List SysOp := atEpoch 17 13 7 ++
  ([gate 17 11396327] ++ ([release 17 11396367] ++
    (atEpoch 30000 40000 11396367 ++
      ([gate 30000 22792687] ++ [release 30000 22792727]))))

theorem call_source (abase sbase epoch : Nat) :
    Expands RelocationInput.program.gadgets [] [] [] 0
      (.call "prepareYReturn" (RelocatedPublic.args abase sbase) (callTime epoch))
      (atEpoch abase sbase epoch) := by
  apply Expands.call (gadget := RelocationInput.gadget) (by rfl) (by rfl) (by rfl)
  change Expands _ [] (RelocatedSource.bindings abase sbase) ["prepareYReturn"]
    (0+epoch) RelocationInput.gadget.body _
  rw [Nat.zero_add]
  exact RelocatedOperations.source abase sbase epoch _ (by decide)

theorem call_ops (abase sbase epoch : Nat) :
    (call abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops =
      atEpoch abase sbase epoch :=
  (call abase sbase epoch).layout.expands.unique (call_source abase sbase epoch)

theorem source_empty : Expands RelocationInput.program.gadgets [] [] [] 0
    RelocationInput.program.body operations := by
  rw [CallerSource.exact_body]
  exact .seq (call_source 17 13 7)
    (.seq (gateBlock 17 11396327).layout.expands
      (.seq (releaseBlock 17 11396367).layout.expands
        (.seq (call_source 30000 40000 11396367)
          (.seq (gateBlock 30000 22792687).layout.expands
            (releaseBlock 30000 22792727).layout.expands))))

theorem exact_ops : CallerSource.block.groups.flatMap GadgetServices.CertifiedGroup.ops =
    operations := CallerSource.block.layout.expands.unique source_empty

theorem source : Expands RelocationInput.program.gadgets RelocationInput.program.witness
    [] [] 0 RelocationInput.program.body operations :=
  MaterializeScopeExtension.expands source_empty
    (BindingExtension.empty RelocationInput.program.witness) []
    (BindingExtension.empty RelocationInput.program.witness)

theorem closed : operations.all (opClosed []) = true :=
  SourceEnvironmentLayout.expanded_closed source

theorem upper : TextResourceAudit.completionNs Input.timing env operations ≤ 22792727 := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  rw [← exact_ops, MachineContract.traceWindows, List.map_flatMap] at member
  obtain ⟨group, present, inside⟩ := List.mem_flatMap.mp member
  have last := PrimitiveSourceCompletion.ends_of_services group.accepted
  obtain ⟨op, found, rfl⟩ := List.mem_map.mp inside
  exact (last op found).trans (CallerWitness.ends group present)

theorem routing_work : ProgramResourceBounds.work Input.timing env [] .routing operations =
    233844000 := by
  simp only [operations, ServiceWorkTransport.append, RelocatedResources.routing_work]
  rfl

#verify_clean call_source
#verify_clean call_ops
#verify_clean source_empty
#verify_clean exact_ops
#verify_clean source
#verify_clean closed
#verify_clean upper
#verify_clean routing_work
end FormalRV.Examples.GE2021PreparationShared.CallerTrace
