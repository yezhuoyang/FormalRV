import FormalRV.Examples.CompilerExport.FullInjectionCertificate

/-! Actual exported T, Y and joint CCZ delivery programs, with sparse source destinations.
The common certificate retains all three declared data inputs and the unbound source holes. -/
namespace FormalRV.CompilerExportTests.FullResourceCertificate

open FormalRV.Compile FormalRV.QParamPPM
open AddressedPauliMatrix TranslationValidation
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

def source : MagicSpecies → FormalRV.QParamQEC.Syntax.SourceFile
  | .tState => MagicPort.source
  | .yState => EncodedY.source
  | .cczState => CCZPort.source

def target : MagicSpecies → FormalRV.QParamQEC.Syntax.File
  | .tState => MagicPort.target
  | .yState => EncodedY.target
  | .cczState => CCZPort.target

abbrev code := FullInjectionCertificate.code
abbrev place := FullInjectionCertificate.place

def sourceWidth (species : MagicSpecies) := 10 + PreparationExecution.arity species

def width (species : MagicSpecies) := 9 * (3 + PreparationExecution.arity species)

def inventory (species : MagicSpecies) : List GroundFactor :=
  (List.range 3).map (fun i ↦ ("LogicData", i, 0, .z)) ++
    (List.range (PreparationExecution.arity species)).map
      (fun i ↦ ("LogicalAncilla", i, 0, .z))

def expansion (species : MagicSpecies) := GuardedTargetExecution.expand
  (target species).gadgets 256 8 (CheckedExecution.targetContext {}) (target species).body.spine

theorem expanded (species : MagicSpecies) : (expansion species).toOption.isSome = true := by
  cases species <;> decide +kernel

def tree (species : MagicSpecies) := (expansion species).toOption.get (expanded species)

def expandedSource (species : MagicSpecies) := SourceExecution.expand (source species).gadgets 8
  (CheckedExecution.sourceContext {}) ((source species).progBody.getD .nop)

theorem matched (species : MagicSpecies) :
    (DynamicReplayProducer.certifyAll code (target species).mergedDecls
      [DynamicFileStructure.initialCursor {}] (expandedSource species) (tree species)).isSome =
        true := by
  cases species <;> decide +kernel

def replay (species : MagicSpecies) :=
  (DynamicReplayProducer.certifyAll code (target species).mergedDecls
    [DynamicFileStructure.initialCursor {}] (expandedSource species) (tree species)).get
      (matched species)

def mapping (species : MagicSpecies) (i : Fin (sourceWidth species)) :
    Option (Fin (code.k * (addresses (inventory species)).length)) :=
  if i.val < 3 then InventoryLogicalLayout.coordinate code.k (inventory species)
    ("LogicData", i.val, 0) else none

theorem generated (species : MagicSpecies) :
    (DynamicFileQuantum.certify (source species) (target species) {} rfl (width species)
      3 (sourceWidth species) place (inventory species) 256 8 256).isOk = true := by
  have rank : CodeRankCertificate.Certificate code :=
    ⟨CodeRankControls.surface3Witness, CodeRankControls.surface3_accepts⟩
  apply DynamicFileCoverage.complete (source species) (target species) {} rfl (width species)
    3 (sourceWidth species) place (inventory species) 256 8 256
    (code := code) (body := (source species).progBody.getD .nop) (tree := tree species)
    (mapping := mapping species)
  · cases species <;> decide +kernel
  · cases species <;> rfl
  · decide +kernel
  · exact rank.signed_consistent
  · exact rank.rank_correct
  · cases species <;> rfl
  · have h := expanded species
    change expansion species = .ok (tree species)
    cases he : expansion species <;>
      simp [he, Except.toOption, tree] at *
  · exact (replay species).plan
  · cases species <;> decide +kernel
  · cases species <;> decide +kernel
  · cases species <;> decide +kernel
  · exact (show (source species).progQubits = some (.lit 3) by cases species <;> rfl)
  · decide +kernel
  · cases species <;> decide +kernel
  · decide +kernel
  · cases species <;> decide +kernel
  · cases species <;> decide +kernel
  · cases species <;> decide +kernel

def certificate (species : MagicSpecies) :=
  (DynamicFileQuantum.certify (source species) (target species) {} rfl (width species)
    3 (sourceWidth species) place (inventory species) 256 8 256).toOption.get (by
      have h := generated species
      cases he : DynamicFileQuantum.certify (source species) (target species) {} rfl
          (width species) 3 (sourceWidth species) place (inventory species) 256 8 256 <;>
        simp [he, Except.isOk, Except.toBool, Except.toOption] at *)

theorem source_execution (species : MagicSpecies) (initial : CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density (certificate species).inputWidth) :
    Instrument.eval (CanonicalPreparation.sourceLeaf 3 (sourceWidth species))
      (source species).gadgets 8 (CheckedExecution.sourceContext {})
        ((source species).progBody.getD .nop)
          ⟨EncodingIsometry.encodeDensity (certificate species).sourceEncoder ρ, initial⟩ =
      .ok (((certificate species).structural.replay.plan.run
        (CursorFileExecution.leaf (certificate species).structural)
        ⟨DynamicFileStructure.initialCursor {},
          ⟨EncodingIsometry.encodeDensity (certificate species).encoder ρ, outcomes⟩⟩).map
            (CursorFileExecution.observation (dataCapacity := 3)
              (sourceWidth := sourceWidth species) (certificate species).structural initial)) :=
  ((certificate species).correct initial outcomes ρ).2.1

#verify_clean expanded
#verify_clean matched
#verify_clean generated
#verify_clean certificate
#verify_clean source_execution

end FormalRV.CompilerExportTests.FullResourceCertificate
