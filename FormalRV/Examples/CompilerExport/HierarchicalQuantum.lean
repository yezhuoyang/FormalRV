import FormalRV.Examples.CompilerExport.HierarchicalFile
import FormalRV.Examples.CompilerExport.ConstructedGuardQuantum
import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalCoverage
import FormalRV.Compile.FileCertificate.CertifiedFuel

/-! The actual nested-guard output and constructed complete file have quantum certificates.
The structural acceptance theorem is uniform in fuel and uses the lowering construction. -/
namespace FormalRV.CompilerExportTests.HierarchicalQuantum

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation HierarchicalFile AddressedPauliMatrix
open FormalRV.CompilerExportTests.GuardComposition.Nested (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def place : Placement := fun address _ ↦ address.2
def inventory : List GroundFactor :=
  [("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def actual := DynamicFileQuantum.certify source target {} rfl 2 0 1 place inventory 32 8 32
theorem actual_accepted : actual.toOption.isSome = true := by decide +kernel
def certificate := actual.toOption.get actual_accepted

theorem generated_accepted :
    (DynamicFileQuantum.certify source generated {} rfl
      2 0 1 place inventory 32 8 32).isOk = true := by decide +kernel

theorem actions_checked :
    (GuardedTargetExecution.atoms (result.output.tree cfg {})).all
      (DynamicFileStructure.checkAction cfg.code 2 place inventory) = true := by decide +kernel

theorem structurally_accepted (fuel loopBudget : Nat) :
    (DynamicFileStructure.certify source generated {} 2 place inventory
      loopBudget fuel result.output.budget).isOk = true := by
  apply (constructed fuel).structural_complete header rfl rfl rfl 2 place inventory loopBudget
  · decide +kernel
  · exact certificate.structural.rank.2
  · exact certificate.structural.rank.1
  · exact certificate.structural.physicalLayout
  · exact actions_checked

theorem source_requirements (fuel : Nat) :
    SourceTraversal.All (SourceTraversal.LeafBounds 0 0 1) source.gadgets fuel
      (CheckedExecution.sourceContext {}) body := by
  refine .seq (.atom (by trivial) ?_) (.seq (.atom (by trivial) ?_)
    (.seq (.atom (by trivial) ?_) (.guard (.guard (.atom (by trivial) ?_)))))
  all_goals exact ⟨rfl, rfl⟩

theorem virtual_layout : VirtualLayout.Valid 2 cfg.code.n place inventory := by
  constructor
  · intro a member i inside
    simp [addresses, inventory] at member
    rcases member with rfl | rfl <;> simp [place, address]
  · intro a ha b hb i hi j hj equal
    simp [addresses, inventory] at ha hb
    change i < 1 at hi
    change j < 1 at hj
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals simp [place, address] at equal ⊢ <;> omega

instance (factors : List GroundFactor) :
    Decidable (PhysicalActionRequirements.Operands cfg.code inventory factors) :=
  decidable_of_iff
    ((∀ f ∈ factors, f.2.2.1 < cfg.code.k) ∧
      (∀ a ∈ addresses factors, a ∈ addresses inventory) ∧ factors.Pairwise factorsCommute)
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.logical, h.present, h.compatible⟩⟩

theorem action_requirements :
    PhysicalActionRequirements.All cfg.code inventory (result.output.tree cfg {}) := by
  change PhysicalActionRequirements.Leaf cfg.code inventory
      (.preparation .tState "LogicalAncilla" (0, 1)) ∧
    (PhysicalActionRequirements.Operands cfg.code inventory [("LogicalAncilla", 0, 0, .z)] ∧
    (PhysicalActionRequirements.Operands cfg.code inventory [("LogicalAncilla", 0, 0, .x)] ∧
    (((PhysicalActionRequirements.Leaf cfg.code inventory
      (.preparation .yState "LogicalAncilla" (1, 2)) ∧ True) ∧ True) ∧ True)))
  simp only [PhysicalActionRequirements.Leaf, and_true]
  constructorm* _ ∧ _ <;> decide +kernel

theorem quantum_constructed (fuel loopBudget : Nat) :
    (DynamicFileQuantum.certify source generated {} rfl 2 0 1 place inventory
      loopBudget fuel result.output.budget).isOk = true := by
  apply (constructed fuel).quantum_complete header rfl rfl rfl rfl 2 0 1 place inventory loopBudget
  · decide +kernel
  · exact certificate.structural.rank.2
  · exact certificate.structural.rank.1
  · exact source_requirements fuel
  · exact virtual_layout
  · exact action_requirements
  · decide
  · decide
  · decide
  · intro i inside; omega

theorem unguarded_refused :
    (DynamicFileQuantum.certify source
      { target with body := ConstructedGuardQuantum.unguard target.body } {} rfl
      2 0 1 place inventory 32 8 32).isOk = false := by decide +kernel

theorem correct (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density certificate.inputWidth) :
    let start : GuardedObservation.State (Density 2) :=
      ⟨DynamicFileStructure.initialCursor {},
        ⟨EncodingIsometry.encodeDensity certificate.encoder ρ, outcomes⟩⟩
    let outputs := certificate.structural.replay.plan.run
      (CursorFileExecution.leaf certificate.structural) start
    GuardedTargetExecution.denote (CursorFileExecution.leaf certificate.structural)
      target.gadgets budget fuel (CheckedExecution.targetContext {}) target.body start.physical =
        .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 1) source.gadgets fuel
      (CheckedExecution.sourceContext {}) (source.progBody.getD .nop)
      ⟨EncodingIsometry.encodeDensity certificate.sourceEncoder ρ, initial⟩ =
        .ok (outputs.map (CursorFileExecution.observation (dataCapacity := 0)
          (sourceWidth := 1) certificate.structural initial)) :=
  CertifiedFuel.correct certificate budget fuel hb hf initial outcomes ρ

#verify_clean actual_accepted
#verify_clean generated_accepted
#verify_clean actions_checked
#verify_clean structurally_accepted
#verify_clean source_requirements
#verify_clean virtual_layout
#verify_clean action_requirements
#verify_clean quantum_constructed
#verify_clean unguarded_refused
#verify_clean correct

end FormalRV.CompilerExportTests.HierarchicalQuantum
