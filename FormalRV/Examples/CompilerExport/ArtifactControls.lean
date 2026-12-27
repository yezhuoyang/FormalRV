import FormalRV.Examples.CompilerExport.ArtifactFixtures
import FormalRV.Compile.FileCertificate.CheckedArtifact
import FormalRV.Compile.FileCertificate.ExecutionCertification
import FormalRV.Compile.FileCertificate.ArtifactCertification
import FormalRV.Compile.Artifact.ArtifactText

/-!
Fresh file readbacks for real OCaml parser -> Rules1 -> printer products. The surface association
checks are proved by kernel reduction, independently of the OCaml exporter. After regeneration,
run this file directly; arbitrary external file reads are not Lake dependency edges.
-/

namespace FormalRV.CompilerArtifactTests.Controls

open FormalRV.QParamQEC.Syntax
open FormalRV.Compile
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement)
open ArtifactText

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

artifact_text_def measurementSource from "compiler/test/fixtures/translation/ArtifactMeasurement.qppm"
artifact_text_def measurementTarget from "compiler/test/fixtures/translation/ArtifactMeasurement.qec"
artifact_text_def loopSource from "compiler/test/fixtures/translation/ArtifactLoop.qppm"
artifact_text_def loopTarget from "compiler/test/fixtures/translation/ArtifactLoop.qec"

def contiguous (code : CodeBlock) : Placement := fun addr i ↦ addr.2 * code.n + i
def inventory (family : String) (blocks : Nat) : List GroundFactor :=
  (List.range blocks).map fun b ↦ (family, b, 0, .z)

def checkPair (s t : String) (source : SourceFile) (target : File) (env : Environment := {}) : Bool :=
  match target.codes, target.progQ with
  | [code], some blocks =>
      let n := env.eval blocks
      CheckedArtifact.check s t source target env (code.n * n) (contiguous code)
        (inventory env.dataFamily n) 1000 8 128
  | _, _ => false

def loopEnvironment : Environment := { vars := [("n", 3)] }

theorem measurement_source_bytes_fresh : some measurementSource = Measurement.sourceText := by rfl
theorem measurement_target_bytes_fresh : measurementTarget = Measurement.qecText := by rfl
theorem loop_source_bytes_fresh : some loopSource = Loop.sourceText := by rfl
theorem loop_target_bytes_fresh : loopTarget = Loop.qecText := by rfl
theorem measurement_source_associated :
    ArtifactSurface.checkSource measurementSource Measurement.source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta measurementSource
  simp only [String.toList_ofList, String.toList_append]
  rfl
theorem measurement_target_associated :
    ArtifactSurface.checkTarget measurementTarget Measurement.target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta measurementTarget
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate, List.foldl,
    String.toList_append, Measurement.target]
  all_goals rfl
theorem loop_source_associated : ArtifactSurface.checkSource loopSource Loop.source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta loopSource
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem loop_target_associated : ArtifactSurface.checkTarget loopTarget Loop.target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta loopTarget
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate, List.foldl,
    String.toList_append, Loop.target]
  all_goals rfl
theorem measurement_metadata_recovered : ArtifactMetadata.file Measurement.target = true := by
  rfl

theorem loop_metadata_recovered : ArtifactMetadata.file Loop.target = true := by
  rfl

private theorem source_chars {text : String} {source : SourceFile}
    (h : ArtifactSurface.checkSource text source = true) :
    (ArtifactSurface.sourceLines source).map (List.map String.toList) =
      some (ArtifactSurface.significantChars text) := by
  simpa [ArtifactSurface.checkSource] using! h

private theorem target_chars {text : String} {target : File}
    (h : ArtifactSurface.checkTarget text target = true) :
    (ArtifactSurface.targetLines target).map String.toList =
      ArtifactSurface.significantChars text := by
  have he : ArtifactSurface.significantChars text =
      (ArtifactSurface.targetLines target).map String.toList := by
    simpa [ArtifactSurface.checkTarget] using! h
  exact he.symm

def measurementCode : CodeBlock := Measurement.target.codes[0]'(by decide)
def loopCode : CodeBlock := Loop.target.codes[0]'(by decide)

private def measurementInstructions : List TargetExecution.Action :=
  (TargetExecution.expand Measurement.target.gadgets 128 8 (CheckedExecution.targetContext {})
    Measurement.target.body.spine).toOption.getD []

private def loopInstructions : List TargetExecution.Action :=
  (TargetExecution.expand Loop.target.gadgets 128 8
    (CheckedExecution.targetContext loopEnvironment) Loop.target.body.spine).toOption.getD []

private def measurementExecution : CheckedExecution.Certificate Measurement.source Measurement.target
    {} 27 (contiguous measurementCode) (inventory "LogicData" 3) 1000 8 128 where
  code := measurementCode
  codeDeclared := by rfl
  body := Measurement.source.progBody.getD .nop
  sourceBody := by rfl
  shape := by rfl
  instructions := measurementInstructions
  expanded := rfl
  matched := by rfl
  operators := by rfl

private def loopExecution : CheckedExecution.Certificate Loop.source Loop.target loopEnvironment
    27 (contiguous loopCode) (inventory "LogicData" 3) 1000 8 128 where
  code := loopCode
  codeDeclared := by rfl
  body := Loop.source.progBody.getD .nop
  sourceBody := by rfl
  shape := by rfl
  instructions := loopInstructions
  expanded := rfl
  matched := by rfl
  operators := by rfl

private theorem measurement_source_metadata : ArtifactMetadata.sourceFile Measurement.source = true := by rfl
private theorem loop_source_metadata : ArtifactMetadata.sourceFile Loop.source = true := by rfl

private def measurementArtifact : CheckedArtifact.Certificate measurementSource measurementTarget
    Measurement.source Measurement.target {} 27 (contiguous measurementCode)
    (inventory "LogicData" 3) 1000 8 128 where
  sourceSurface := ArtifactSurface.checkSource_sound _ _ measurement_source_associated
  targetSurface := ArtifactSurface.checkTarget_sound _ _ measurement_target_associated
  sourceNames := measurement_source_metadata
  targetMetadata := measurement_metadata_recovered
  quantum := measurementExecution

private def loopArtifact : CheckedArtifact.Certificate loopSource loopTarget Loop.source Loop.target
    loopEnvironment 27 (contiguous loopCode) (inventory "LogicData" 3) 1000 8 128 where
  sourceSurface := ArtifactSurface.checkSource_sound _ _ loop_source_associated
  targetSurface := ArtifactSurface.checkTarget_sound _ _ loop_target_associated
  sourceNames := loop_source_metadata
  targetMetadata := loop_metadata_recovered
  quantum := loopExecution
theorem measurement_artifact_certified :
    checkPair measurementSource measurementTarget Measurement.source Measurement.target = true := by
  change CheckedArtifact.check measurementSource measurementTarget Measurement.source
    Measurement.target {} 27 (contiguous measurementCode) (inventory "LogicData" 3) 1000 8 128 = true
  exact ArtifactCertification.checked_check measurementArtifact
theorem retained_loop_artifact_certified :
    checkPair loopSource loopTarget Loop.source Loop.target loopEnvironment = true := by
  change CheckedArtifact.check loopSource loopTarget Loop.source Loop.target loopEnvironment
    27 (contiguous loopCode) (inventory "LogicData" 3) 1000 8 128 = true
  exact ArtifactCertification.checked_check loopArtifact
theorem changed_preparation_refused : ArtifactSurface.checkTarget
    (ArtifactSurface.replaceText measurementTarget "prepare |+>" "prepare |0>") Measurement.target = false := by
  unfold ArtifactSurface.checkTarget
  rw [target_chars measurement_target_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta measurementTarget
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem changed_merged_dimension_refused : ArtifactSurface.checkTarget
    (ArtifactSurface.replaceText measurementTarget "k=sum(k)-rank(P_mod_base_checks)" "k=sum(k)") Measurement.target = false := by
  unfold ArtifactSurface.checkTarget
  rw [target_chars measurement_target_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta measurementTarget
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem changed_selector_refused : ArtifactSurface.checkTarget
    (ArtifactSurface.replaceText measurementTarget "frame on c[4,6)" "frame on c[0,2)") Measurement.target = false := by
  unfold ArtifactSurface.checkTarget
  rw [target_chars measurement_target_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta measurementTarget
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem changed_source_operator_refused : ArtifactSurface.checkSource
    (ArtifactSurface.replaceText measurementSource "frame Z data[0]" "frame X data[0]") Measurement.source = false := by
  unfold ArtifactSurface.checkSource
  rw [source_chars measurement_source_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta measurementSource
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem extra_instruction_refused : ArtifactSurface.checkTarget
    (measurementTarget ++ "  frame X[LogicData[0][0]]\n") Measurement.target = false := by
  unfold ArtifactSurface.checkTarget
  rw [target_chars measurement_target_associated]
  unfold ArtifactSurface.significantChars
  delta measurementTarget
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem changed_indentation_refused : ArtifactSurface.checkSource
    (ArtifactSurface.replaceText measurementSource "    frame" "  frame") Measurement.source = false := by
  unfold ArtifactSurface.checkSource
  rw [source_chars measurement_source_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta measurementSource
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem changed_resource_footer_refused : ArtifactSurface.checkTarget
    (ArtifactSurface.replaceText measurementTarget "frames: 1" "frames: 0") Measurement.target = false := by
  unfold ArtifactSurface.checkTarget
  rw [target_chars measurement_target_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta measurementTarget
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem missing_loop_refused : ArtifactSurface.checkSource
    (ArtifactSurface.replaceText loopSource "  for 0 <= i < n:" "") Loop.source = false := by
  unfold ArtifactSurface.checkSource
  rw [source_chars loop_source_associated]
  unfold ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta loopSource
  simp only [String.toList_ofList, String.toList_append]
  rfl

def changeExtract (parents : Bool) : Prog → Prog
  | .seq a b => .seq (changeExtract parents a) (changeExtract parents b)
  | .stmt (.extract r (some e)) => .stmt (.extract r (some
      (if parents then { e with eparents := some [] } else { e with eblocks := 1 })))
  | p => p
def wrongParents : File := { Measurement.target with body := changeExtract true Measurement.target.body }
def wrongCapacity : File := { Measurement.target with body := changeExtract false Measurement.target.body }
def wrongTotals : File := { Measurement.target with ftotals := { Measurement.target.ftotals with tAnc := .lit 0 } }

theorem erased_parent_mutation_has_same_text :
    ArtifactSurface.checkTarget measurementTarget wrongParents = true := by
  unfold ArtifactSurface.checkTarget
  rw [show ArtifactSurface.targetLines wrongParents =
    ArtifactSurface.targetLines Measurement.target from rfl]
  exact measurement_target_associated

theorem erased_parent_mutation_refused : ArtifactMetadata.file wrongParents = false := by
  rfl
theorem erased_capacity_mutation_has_same_text :
    ArtifactSurface.checkTarget measurementTarget wrongCapacity = true := by
  unfold ArtifactSurface.checkTarget
  rw [show ArtifactSurface.targetLines wrongCapacity =
    ArtifactSurface.targetLines Measurement.target from rfl]
  exact measurement_target_associated

theorem erased_capacity_mutation_refused : ArtifactMetadata.file wrongCapacity = false := by
  rfl
theorem erased_totals_mutation_has_same_text :
    ArtifactSurface.checkTarget measurementTarget wrongTotals = true := by
  unfold ArtifactSurface.checkTarget
  rw [show ArtifactSurface.targetLines wrongTotals =
    ArtifactSurface.targetLines Measurement.target from rfl]
  exact measurement_target_associated

theorem erased_totals_semantically_irrelevant : ArtifactMetadata.file wrongTotals = true := by
  rfl



theorem measurement_artifact_receipt_available :
    Nonempty (CheckedArtifact.Certificate measurementSource measurementTarget
      Measurement.source Measurement.target {} 27 (contiguous measurementCode)
      (inventory "LogicData" 3) 1000 8 128) := by
  apply CheckedArtifact.check_sound
  exact measurement_artifact_certified

#verify_clean measurement_source_bytes_fresh
#verify_clean measurement_target_bytes_fresh
#verify_clean loop_source_bytes_fresh
#verify_clean loop_target_bytes_fresh
#verify_clean measurement_source_associated
#verify_clean measurement_target_associated
#verify_clean loop_source_associated
#verify_clean loop_target_associated
#verify_clean measurement_metadata_recovered
#verify_clean loop_metadata_recovered
#verify_clean measurement_artifact_certified
#verify_clean retained_loop_artifact_certified
#verify_clean changed_preparation_refused
#verify_clean changed_merged_dimension_refused
#verify_clean changed_selector_refused
#verify_clean changed_source_operator_refused
#verify_clean extra_instruction_refused
#verify_clean changed_indentation_refused
#verify_clean changed_resource_footer_refused
#verify_clean missing_loop_refused
#verify_clean erased_parent_mutation_has_same_text
#verify_clean erased_parent_mutation_refused
#verify_clean erased_capacity_mutation_has_same_text
#verify_clean erased_capacity_mutation_refused
#verify_clean erased_totals_mutation_has_same_text
#verify_clean erased_totals_semantically_irrelevant
#verify_clean measurement_artifact_receipt_available

end FormalRV.CompilerArtifactTests.Controls
