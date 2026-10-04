import FormalRV.Compile.FileCertificate.FileFuel
import FormalRV.Examples.CompilerExport.ParameterGap
import FormalRV.Examples.CompilerExport.HierarchicalQuantum
import FormalRV.Examples.CompilerExport.EmbeddedScopeQuantum

/-! The common producer constructs complete quantum receipts for actual sparse allocations
and preserves uniform acceptance of files constructed by the hierarchical compiler. -/
namespace FormalRV.CompilerExportTests.CommonReceipt

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation AddressedPauliMatrix
open ParameterGapFixture (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def actual (n : Fin 2) := FileQuantum.certify source target (ParameterGap.environment n) rfl
  3 0 2 ParameterGap.place ParameterGap.inventory 32 8 32

theorem accepted : ∀ n, (actual n).toOption.isSome = true := by decide +kernel

def certificate (n : Fin 2) := (actual n).toOption.get (accepted n)

theorem correct (n : Fin 2) (budget fuel : Nat) (hb : 32 ≤ budget) (hf : 8 ≤ fuel)
    (initial : CReg → Nat → Bool) (outcomes : TargetExecution.Pair → Bool)
    (ρ : Density (certificate n).inputWidth) :
    let c := certificate n
    let start : GuardedObservation.State (Density 3) :=
      ⟨DynamicFileStructure.initialCursor (ParameterGap.environment n),
        ⟨EncodingIsometry.encodeDensity c.encoder ρ, outcomes⟩⟩
    let outputs := c.structural.replay.plan.run (FileExecution.leaf c.structural) start
    GuardedTargetExecution.denote (FileExecution.leaf c.structural) target.gadgets budget fuel
        (CheckedExecution.targetContext (ParameterGap.environment n)) target.body start.physical =
      .ok (outputs.map GuardedObservation.State.physical) ∧
    Instrument.eval (CanonicalPreparation.sourceLeaf 0 2) source.gadgets fuel
        (CheckedExecution.sourceContext (ParameterGap.environment n)) (source.progBody.getD .nop)
        ⟨EncodingIsometry.encodeDensity c.sourceEncoder ρ, initial⟩ =
      .ok (outputs.map (FileExecution.observation (dataCapacity := 0) (sourceWidth := 2)
        c.structural initial)) :=
  FileFuel.correct (certificate n) budget fuel hb hf initial outcomes ρ

theorem constructed (fuel loopBudget : Nat) :
    (FileQuantum.certify GuardComposition.Nested.source HierarchicalFile.generated {} rfl
      2 0 1 HierarchicalQuantum.place HierarchicalQuantum.inventory loopBudget fuel
      HierarchicalFile.result.output.budget).isOk = true := by
  apply (HierarchicalFile.constructed fuel).common_quantum_complete HierarchicalFile.header
    rfl rfl rfl rfl 2 0 1 HierarchicalQuantum.place HierarchicalQuantum.inventory loopBudget
  · decide +kernel
  · exact HierarchicalQuantum.certificate.structural.rank.2
  · exact HierarchicalQuantum.certificate.structural.rank.1
  · exact HierarchicalQuantum.source_requirements fuel
  · exact HierarchicalQuantum.virtual_layout
  · exact HierarchicalQuantum.action_requirements
  · decide
  · decide
  · decide
  · intro i inside; omega

def corruptMagic : FormalRV.QParamQEC.Syntax.Prog → FormalRV.QParamQEC.Syntax.Prog
  | .stmt (.magic _ count band) => .stmt (.magic .cczState count band)
  | .seq first second => .seq (corruptMagic first) (corruptMagic second)
  | .forRange name lo hi inside => .forRange name lo hi (corruptMagic inside)
  | .guard selectors inside => .guard selectors (corruptMagic inside)
  | program => program

theorem wrong_delivery_refused : ∀ n,
    (FileQuantum.certify source { target with body := corruptMagic target.body }
      (ParameterGap.environment n) rfl 3 0 2 ParameterGap.place ParameterGap.inventory
      32 8 32).isOk = false := by decide +kernel

theorem missing_embedding_refused :
    (FileQuantum.certify
      { EmbeddedScopeFixture.source with
        progBody := some (EmbeddedScopeQuantum.eraseEmbeddings EmbeddedScope.body) }
      EmbeddedScopeFixture.target (EmbeddedScope.environment 2) rfl
      6 4 6 EmbeddedScopeQuantum.place EmbeddedScopeQuantum.inventory 64 8 64).isOk = false :=
  by decide +kernel

#verify_clean accepted
#verify_clean correct
#verify_clean constructed
#verify_clean wrong_delivery_refused
#verify_clean missing_embedding_refused

end FormalRV.CompilerExportTests.CommonReceipt
