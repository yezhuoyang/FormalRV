import FormalRV.Compile.Extraction.SignedExtraction
import FormalRV.Compile.Extraction.ExtractionStorage
import FormalRV.Compile.Extraction.ExtractionSequence
import FormalRV.Compile.Extraction.ExtractionLoops
import FormalRV.Compile.Admission.QecFamilyScope
import FormalRV.Compile.Admission.QecFamilyExtent
import FormalRV.Compile.Admission.QecScalarScope
import FormalRV.Compile.Admission.QecOperandFamilies
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput

/-! Automatic source-linked certification for the direct extract/decode lowering branch.
The source, machine, specification, and output files are explicit. The command produces proofs and
reuses the canonical resource/SSA and quantum validators. Unsupported source shapes fail;
this finite local certifier is not a universal theorem about the OCaml executable.
-/
namespace FormalRV.Compile.ExtractionCertificateCommand
open Lean Elab Command
open FormalRV.Compile FormalRV.QParamSpecSys

syntax "sys_certify_qec_extraction " "from " str " on " str " under " str " to " str : command
syntax "sys_certify_qec_extraction_sequence " "from " str " on " str " under " str
  " to " str : command

private def certify (sequence : Bool) (qec machine spec system : TSyntax `str) :
    CommandElabM Unit := do
    let emit (command : Syntax) : CommandElabM Unit := do
      elabCommand command
      if (← get).messages.hasErrors then
        throwError "QEC extraction certification stopped after a failed prerequisite"
    let program := mkIdent `program
    let raw := mkIdent `raw
    let timing := mkIdent `timing
    let fields := mkIdent `machineFields
    let input := mkIdent `machineInput
    let agreement := mkIdent `machine_input_agrees
    let inputSpecs := mkIdent `specificationInput
    let outputSpecs := mkIdent `specFields
    let specAgreement := mkIdent `specification_input_agrees
    let text := mkIdent `qecText
    let source := mkIdent `qecSource
    let surface := mkIdent `qec_source_text
    let code := mkIdent `qecCode
    let data := mkIdent `extractionOps
    let decoder := mkIdent `extractionDecoder
    let request := mkIdent `extractionRequest
    let checked := mkIdent `qec_extraction_checked
    let quantum := mkIdent `qec_quantum_branch
    let storage := mkIdent `qec_storage_checked
    emit (← `(sys_certify_scheduled_resources from $system))
    emit (← `(sys_contract_fields $input "machine" from $machine))
    emit (← `(theorem $agreement : ($input).Perm $fields := by decide +kernel))
    emit (← `(sys_specification_input $inputSpecs from $spec against $system))
    emit (← `(theorem $specAgreement : ($inputSpecs).Perm $outputSpecs := by decide +kernel))
    emit (← `(artifact_text_def $text from $qec))
    emit (← `(artifact_qec_def $source := ArtifactRead.target $text))
    emit (← `(theorem $surface : ArtifactSurface.significantLines $text =
        (ArtifactSurface.targetLines $source).dropLast :=
      ArtifactSurface.checkTargetWithoutSummary_sound $text $source (by
        unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
        delta $text
        rw [String.toList_ofList]
        decide +kernel)))
    emit (← `(def $code := ($source).codes[0]'(by decide +kernel)))
    let familyScope := mkIdent `qec_family_scope
    emit (← `(theorem $familyScope : QecFamilyScope.check ($code).name $source = true := by
      decide +kernel))
    emit (← `(#verify_clean $familyScope))
    let familyExtent := mkIdent `qec_family_extent
    emit (← `(theorem $familyExtent : QecFamilyExtent.check ($code).name $source = true := by
      decide +kernel))
    emit (← `(#verify_clean $familyExtent))
    let scalarScope := mkIdent `qec_scalar_scope
    emit (← `(theorem $scalarScope : QecScalarScope.checkFile $source = true := by
      decide +kernel))
    emit (← `(#verify_clean $scalarScope))
    let operandFamilies := mkIdent `qec_operand_families
    emit (← `(theorem $operandFamilies : QecOperandFamilies.checkFile $source = true := by
      decide +kernel))
    emit (← `(#verify_clean $operandFamilies))
    if sequence then
      let instructions := mkIdent `qecInstructions
      let expanded := mkIdent `qecExpandedSource
      let expansion := mkIdent `qec_expansion_checked
      let control := mkIdent `qec_control_flow
      let sourceRegions := mkIdent `qec_source_regions
      let regions := mkIdent `extractionRegions
      let ordered := mkIdent `qec_extraction_ordered
      let decoded := mkIdent `qec_decoders_checked
      let addresses := mkIdent `qec_record_mapping
      emit (← `(def $instructions :=
        (ExtractionLoops.expand ($program).env ($source).body).get (by decide +kernel)))
      emit (← `(theorem $expansion : ExtractionLoops.expand ($program).env ($source).body =
          some $instructions := by decide +kernel))
      emit (← `(def $control := ExtractionLoops.source_link $expansion))
      emit (← `(def $expanded := ExtractionLoops.normalized $source $instructions))
      emit (← `(def $regions :=
        (ExtractionSequence.infer $expanded ($program).env $raw).get (by decide +kernel)))
      emit (← `(theorem $checked : ExtractionSequence.check $expanded $code $timing ($program).env
          $regions $raw = true := by decide +kernel))
      emit (← `(def $sourceRegions := ExtractionLoops.checked_source $expansion $checked))
      emit (← `(def $quantum := ExtractionSequence.checked_branch $checked))
      emit (← `(def $storage := ExtractionSequence.checked_storage $checked))
      emit (← `(def $ordered := ExtractionSequence.checked_order $checked))
      emit (← `(def $decoded := ExtractionSequence.checked_decoders $checked))
      emit (← `(def $addresses := ExtractionSequence.checked_addresses $checked))
      emit (← `(#verify_clean $ordered))
      emit (← `(#verify_clean $decoded))
      emit (← `(#verify_clean $addresses))
      emit (← `(#verify_clean $expansion))
      emit (← `(#verify_clean $control))
      emit (← `(#verify_clean $sourceRegions))
    else
      emit (← `(def $data := ($raw).take (($raw).length - 1)))
      emit (← `(def $decoder := ($raw)[($raw).length - 1]'(by decide +kernel)))
      emit (← `(def $request := (DirectExtraction.read $source).get (by decide +kernel)))
      emit (← `(theorem $checked : SignedExtraction.check $source $code $timing ($program).env
          $data $decoder $raw = true := by decide +kernel))
      emit (← `(def $quantum := SignedExtraction.checked_branch $checked))
      emit (← `(theorem $storage : ExtractionStorage.check $code ($program).env $request $raw =
          true := by decide +kernel))
    for proof in [agreement, specAgreement, surface, checked, quantum, storage] do
      emit (← `(#verify_clean $proof))

elab_rules : command
  | `(sys_certify_qec_extraction from $qec:str on $machine:str under $spec:str to $system:str) =>
      certify false qec machine spec system
  | `(sys_certify_qec_extraction_sequence from $qec:str on $machine:str under $spec:str
      to $system:str) => certify true qec machine spec system

end FormalRV.Compile.ExtractionCertificateCommand
