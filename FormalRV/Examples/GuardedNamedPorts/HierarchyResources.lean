import FormalRV.Examples.GuardedNamedPorts.Hierarchy
import FormalRV.QParamSpecSys.Guarded.GuardedHierarchyPlanning

/-! Complete recursive source boundaries accompany the same physical upper/lower certificate.
Local child proofs are imported; these joining rules do not replay their implementations.
The two additional kernel controls isolate skipped-port ownership and idle child workspace.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Hierarchy
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly Opaque
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

theorem every_path_resources (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body trace) :
    ∃ boundary : Block (timing slow) (env slow) (VerifiedResources.factoryDemand []) trace,
      GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
        (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (file slow).body trace
        boundary.entries ∧
      Nonempty (Admission boundary (VerifiedResources.dataInputs 4)
        (supply slow) 4 (upperNs slow)) ∧
      ∃ checked : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4
          (asProgram boundary.ops), checked.ops = boundary.ops ∧
        AuthoredResourceSpec.Budget.check ⟨4, upperNs slow⟩ checked = true ∧
        ∀ (body : SysProg) (candidate : VerifiedResources.Certificate (timing slow) (env slow)
            (supply slow) [] 4 body),
          ProgramResourceBounds.SameInstructions boundary.ops candidate.ops →
          4 ≤ candidate.ledger.peak ∧ (timing slow).decoderLatencyNs ≤
            TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops := by
  obtain ⟨a, b, rfl⟩ := source_choices slow trace allowed
  obtain ⟨checked, exactOps, upper⟩ := (admitted slow a b).certified_block (state slow a b)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
  refine ⟨block slow a b, source_hierarchy slow a b, ⟨admitted slow a b⟩,
    checked, exactOps, upper, ?_⟩
  intro body candidate same
  have image := SystemPathReification.unique (reified slow a b) (block slow a b).exact
  exact (lowerEvidence slow a b).every_schedule candidate (image ▸ same)

theorem skipped_witness (slow : Bool) :
    SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2 (env slow) 0
      (file slow).body (events slow false false) ∧
    GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (file slow).body
      (events slow false false) (block slow false false).entries ∧
    Nonempty (Admission (block slow false false) (VerifiedResources.dataInputs 4)
      (supply slow) 4 (upperNs slow)) :=
  ⟨skipped_source_path slow, source_hierarchy slow false false, ⟨admitted slow false false⟩⟩

theorem nested_overlap_refused (slow : Bool) :
    (CallMemory.certify (timing slow) (env slow)
      [.call (childImplementation slow false false).summary,
        .call (childImplementation slow false false).summary]
      (parent slow).inferred.interface.borrowed).isNone = true := by
  cases slow <;> decide +kernel

def extraSlotMemory (slow : Bool) := (CallMemory.certify (timing slow) (env slow)
  [.call {(childImplementation slow false false).summary with privateSlots := 1},
    .call (childImplementation slow true false).summary]
  (parent slow).inferred.interface.borrowed).get (by cases slow <;> decide +kernel)

theorem idle_private_slot_exceeds_parent (slow : Bool) :
    (extraSlotMemory slow).final.peak = 3 ∧
      (parent slow).budget.qubits < (extraSlotMemory slow).final.peak := by
  cases slow <;> decide +kernel

#verify_clean every_path_resources
#verify_clean skipped_witness
#verify_clean nested_overlap_refused
#verify_clean idle_private_slot_exceeds_parent
end FormalRV.Examples.GuardedNamedPorts.Hierarchy
