import FormalRV.Compile.Passes.EndToEnd
import FormalRV.Compile.ArtifactRead
import FormalRV.Compile.ArtifactText
import FormalRV.Compile.ArtifactReflection
import FormalRV.QParamSpecPPM.FromQppm

/-!
# R1's printed programs, validated against the verified layout rules

For every `.qppm` example whose program body lies inside the L5 rules and whose R1 output is
on disk, this module proves, in the kernel:

* `*_target`, `*_source`: the kernel-checked readers parse the two files to the cached terms;
* `*_valid`: `Passes.validateBody` accepts the pair.  The Lean selection (L3, L4) of the
  source body is laid out by `Layout.derive`, whose results are derivations of the rules
  (`derive_sound`), and the rules' output converts to R1's printed body (`Conv.conv_sound`).

With `compile_sound_validate`, each validated body implements its source for every code
model satisfying the encoding interface and every parameter point where the operands are
valid (`LeavesOK`).  `PassesGeneralCode` instantiates that for the [[5,1,3]] receipt.

The artifacts cover single and multi-block measurements with symbolically aliased blocks
(`20_ZZmerge`), conditional frames, loops (`92_PauliLoop`, `30_LoopMerge`, `ArtifactLoop`),
codes other than the surface code (`ArtifactGeneralCode`, `ArtifactEncoded`), and magic-state
and stabilizer-state preparations on source ancilla ports, repeated (`ArtifactRepeatPreparation`),
under runtime guards (`ArtifactGuardedPreparation`, `ArtifactGuardedOverwrite`), and a
three-port `|CCZ⟩` preparation on a code with two logical qubits per block (`MultiLogical`).
-/

namespace FormalRV.CompilerArtifactTests.PassesLayoutValidation

open Lean Elab Command Term Meta
open FormalRV.Compile FormalRV.Compile.Passes FormalRV.Compile.Passes.Layout
open FormalRV.QParamPPM (QParamPPMAST)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Cache a parsed source body as a definition.  This proves nothing: each use proves the
association with the file text separately, in the kernel. -/
syntax "passes_body_def " ident " := " term : command
elab_rules : command
  | `(passes_body_def $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (Option QParamPPMAST)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let some value ← unsafe Meta.evalExpr (Option QParamPPMAST) type expression
      | throwError "QParamPPM artifact reader refused the input"
    Lean.addAndCompile (.defnDecl {
      name := (← getCurrNamespace) ++ name.getId, levelParams := []
      type := toTypeExpr QParamPPMAST, value := toExpr value
      hints := .regular 0, safety := .safe })

/-- The program body of a `.qppm` file. -/
def sourceBody (text : String) : Option QParamPPMAST := (ArtifactRead.source text).bind (·.progBody)

/-- Validate a body against a printed file: one declared code, `d` rounds per surgery, merged
types named by arity, data family `LogicData`. -/
def validateTarget (p : QParamPPMAST) (t : FormalRV.QParamQEC.Syntax.File) : Bool :=
  match t.codes with
  | [code] => validateBody "LogicData" ⟨code.d, fun n ↦ "merged" ++ toString n, [], fun _ ↦ none, fun _ ↦ false, true⟩
      code.stabs.length code.k (fun _ ↦ none) (.lit 0) p t.body
  | _ => false

/-! ### `90_Pauli` -/

artifact_text_def pauliQppm from "FormalRV/Examples/Pauli/90_Pauli.qppm"
artifact_text_def pauliQec from "FormalRV/Examples/Pauli/90_Pauli.qec"
artifact_qec_def pauliTarget := ArtifactRead.target pauliQec
passes_body_def pauliBody := sourceBody pauliQppm

theorem pauli_target : ArtifactRead.target pauliQec = some pauliTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars pauliQec
  simp only [String.toList_ofList]
  decide +kernel

theorem pauli_source : sourceBody pauliQppm = some pauliBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    pauliQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem pauli_valid : validateTarget pauliBody pauliTarget = true := by decide +kernel

/-! ### `91_PauliSeq` -/

artifact_text_def pauliSeqQppm from "FormalRV/Examples/PauliSeq/91_PauliSeq.qppm"
artifact_text_def pauliSeqQec from "FormalRV/Examples/PauliSeq/91_PauliSeq.qec"
artifact_qec_def pauliSeqTarget := ArtifactRead.target pauliSeqQec
passes_body_def pauliSeqBody := sourceBody pauliSeqQppm

theorem pauliSeq_target : ArtifactRead.target pauliSeqQec = some pauliSeqTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars pauliSeqQec
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliSeq_source : sourceBody pauliSeqQppm = some pauliSeqBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    pauliSeqQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliSeq_valid : validateTarget pauliSeqBody pauliSeqTarget = true := by decide +kernel

/-! ### `92_PauliLoop` -/

artifact_text_def pauliLoopQppm from "FormalRV/Examples/PauliLoop/92_PauliLoop.qppm"
artifact_text_def pauliLoopQec from "FormalRV/Examples/PauliLoop/92_PauliLoop.qec"
artifact_qec_def pauliLoopTarget := ArtifactRead.target pauliLoopQec
passes_body_def pauliLoopBody := sourceBody pauliLoopQppm

theorem pauliLoop_target : ArtifactRead.target pauliLoopQec = some pauliLoopTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars pauliLoopQec
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliLoop_source : sourceBody pauliLoopQppm = some pauliLoopBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    pauliLoopQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliLoop_valid : validateTarget pauliLoopBody pauliLoopTarget = true := by decide +kernel

/-! ### `93_PauliCond` -/

artifact_text_def pauliCondQppm from "FormalRV/Examples/PauliCond/93_PauliCond.qppm"
artifact_text_def pauliCondQec from "FormalRV/Examples/PauliCond/93_PauliCond.qec"
artifact_qec_def pauliCondTarget := ArtifactRead.target pauliCondQec
passes_body_def pauliCondBody := sourceBody pauliCondQppm

theorem pauliCond_target : ArtifactRead.target pauliCondQec = some pauliCondTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars pauliCondQec
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliCond_source : sourceBody pauliCondQppm = some pauliCondBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    pauliCondQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem pauliCond_valid : validateTarget pauliCondBody pauliCondTarget = true := by decide +kernel

/-! ### `10_DJ` -/

artifact_text_def djQppm from "FormalRV/Examples/QParamPPM/10_DJ.qppm"
artifact_text_def djQec from "FormalRV/Examples/QParamPPM/10_DJ.qec"
artifact_qec_def djTarget := ArtifactRead.target djQec
passes_body_def djBody := sourceBody djQppm

theorem dj_target : ArtifactRead.target djQec = some djTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars djQec
  simp only [String.toList_ofList]
  decide +kernel

theorem dj_source : sourceBody djQppm = some djBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    djQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem dj_valid : validateTarget djBody djTarget = true := by decide +kernel

/-! ### `20_ZZmerge` -/

artifact_text_def zzMergeQppm from "FormalRV/Examples/QParamPPM/20_ZZmerge.qppm"
artifact_text_def zzMergeQec from "FormalRV/Examples/QParamPPM/20_ZZmerge.qec"
artifact_qec_def zzMergeTarget := ArtifactRead.target zzMergeQec
passes_body_def zzMergeBody := sourceBody zzMergeQppm

theorem zzMerge_target : ArtifactRead.target zzMergeQec = some zzMergeTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars zzMergeQec
  simp only [String.toList_ofList]
  decide +kernel

theorem zzMerge_source : sourceBody zzMergeQppm = some zzMergeBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    zzMergeQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem zzMerge_valid : validateTarget zzMergeBody zzMergeTarget = true := by decide +kernel

/-! ### `30_LoopMerge` -/

artifact_text_def loopMergeQppm from "FormalRV/Examples/QParamPPM/30_LoopMerge.qppm"
artifact_text_def loopMergeQec from "FormalRV/Examples/QParamPPM/30_LoopMerge.qec"
artifact_qec_def loopMergeTarget := ArtifactRead.target loopMergeQec
passes_body_def loopMergeBody := sourceBody loopMergeQppm

theorem loopMerge_target : ArtifactRead.target loopMergeQec = some loopMergeTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars loopMergeQec
  simp only [String.toList_ofList]
  decide +kernel

theorem loopMerge_source : sourceBody loopMergeQppm = some loopMergeBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    loopMergeQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem loopMerge_valid : validateTarget loopMergeBody loopMergeTarget = true := by decide +kernel

/-! ### `ArtifactEncoded` -/

artifact_text_def encodedQppm from "compiler/test/fixtures/translation/ArtifactEncoded.qppm"
artifact_text_def encodedQec from "compiler/test/fixtures/translation/ArtifactEncoded.qec"
artifact_qec_def encodedTarget := ArtifactRead.target encodedQec
passes_body_def encodedBody := sourceBody encodedQppm

theorem encoded_target : ArtifactRead.target encodedQec = some encodedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars encodedQec
  simp only [String.toList_ofList]
  decide +kernel

theorem encoded_source : sourceBody encodedQppm = some encodedBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    encodedQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem encoded_valid : validateTarget encodedBody encodedTarget = true := by decide +kernel

/-! ### `ArtifactGeneralCode` -/

artifact_text_def generalCodeQppm from "compiler/test/fixtures/translation/ArtifactGeneralCode.qppm"
artifact_text_def generalCodeQec from "compiler/test/fixtures/translation/ArtifactGeneralCode.qec"
artifact_qec_def generalCodeTarget := ArtifactRead.target generalCodeQec
passes_body_def generalCodeBody := sourceBody generalCodeQppm

theorem generalCode_target : ArtifactRead.target generalCodeQec = some generalCodeTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars generalCodeQec
  simp only [String.toList_ofList]
  decide +kernel

theorem generalCode_source : sourceBody generalCodeQppm = some generalCodeBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    generalCodeQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem generalCode_valid : validateTarget generalCodeBody generalCodeTarget = true := by decide +kernel

/-! ### `ArtifactLoop` -/

artifact_text_def artifactLoopQppm from "compiler/test/fixtures/translation/ArtifactLoop.qppm"
artifact_text_def artifactLoopQec from "compiler/test/fixtures/translation/ArtifactLoop.qec"
artifact_qec_def artifactLoopTarget := ArtifactRead.target artifactLoopQec
passes_body_def artifactLoopBody := sourceBody artifactLoopQppm

theorem artifactLoop_target : ArtifactRead.target artifactLoopQec = some artifactLoopTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars artifactLoopQec
  simp only [String.toList_ofList]
  decide +kernel

theorem artifactLoop_source : sourceBody artifactLoopQppm = some artifactLoopBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    artifactLoopQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem artifactLoop_valid : validateTarget artifactLoopBody artifactLoopTarget = true := by decide +kernel

/-! ### `ArtifactMeasurement` -/

artifact_text_def measurementQppm from "compiler/test/fixtures/translation/ArtifactMeasurement.qppm"
artifact_text_def measurementQec from "compiler/test/fixtures/translation/ArtifactMeasurement.qec"
artifact_qec_def measurementTarget := ArtifactRead.target measurementQec
passes_body_def measurementBody := sourceBody measurementQppm

theorem measurement_target : ArtifactRead.target measurementQec = some measurementTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars measurementQec
  simp only [String.toList_ofList]
  decide +kernel

theorem measurement_source : sourceBody measurementQppm = some measurementBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    measurementQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem measurement_valid : validateTarget measurementBody measurementTarget = true := by decide +kernel

/-! ### `ArtifactRepeatPreparation` -/

artifact_text_def repeatPrepQppm from "compiler/test/fixtures/translation/ArtifactRepeatPreparation.qppm"
artifact_text_def repeatPrepQec from "compiler/test/fixtures/translation/ArtifactRepeatPreparation.qec"
artifact_qec_def repeatPrepTarget := ArtifactRead.target repeatPrepQec
passes_body_def repeatPrepBody := sourceBody repeatPrepQppm

theorem repeatPrep_target : ArtifactRead.target repeatPrepQec = some repeatPrepTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars repeatPrepQec
  simp only [String.toList_ofList]
  decide +kernel

theorem repeatPrep_source : sourceBody repeatPrepQppm = some repeatPrepBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    repeatPrepQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem repeatPrep_valid : validateTarget repeatPrepBody repeatPrepTarget = true := by decide +kernel

/-! ### `ArtifactGuardedPreparation` -/

artifact_text_def guardedPrepQppm from "compiler/test/fixtures/translation/ArtifactGuardedPreparation.qppm"
artifact_text_def guardedPrepQec from "compiler/test/fixtures/translation/ArtifactGuardedPreparation.qec"
artifact_qec_def guardedPrepTarget := ArtifactRead.target guardedPrepQec
passes_body_def guardedPrepBody := sourceBody guardedPrepQppm

theorem guardedPrep_target : ArtifactRead.target guardedPrepQec = some guardedPrepTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars guardedPrepQec
  simp only [String.toList_ofList]
  decide +kernel

theorem guardedPrep_source : sourceBody guardedPrepQppm = some guardedPrepBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    guardedPrepQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem guardedPrep_valid : validateTarget guardedPrepBody guardedPrepTarget = true := by decide +kernel

/-! ### `ArtifactGuardedOverwrite` -/

artifact_text_def guardedOverwriteQppm from "compiler/test/fixtures/translation/ArtifactGuardedOverwrite.qppm"
artifact_text_def guardedOverwriteQec from "compiler/test/fixtures/translation/ArtifactGuardedOverwrite.qec"
artifact_qec_def guardedOverwriteTarget := ArtifactRead.target guardedOverwriteQec
passes_body_def guardedOverwriteBody := sourceBody guardedOverwriteQppm

theorem guardedOverwrite_target : ArtifactRead.target guardedOverwriteQec = some guardedOverwriteTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars guardedOverwriteQec
  simp only [String.toList_ofList]
  decide +kernel

theorem guardedOverwrite_source : sourceBody guardedOverwriteQppm = some guardedOverwriteBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    guardedOverwriteQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem guardedOverwrite_valid : validateTarget guardedOverwriteBody guardedOverwriteTarget = true := by decide +kernel

/-! ### `MultiLogical` -/

artifact_text_def multiLogicalQppm from "FormalRV/Examples/ResourceComposition/MultiLogical.qppm"
artifact_text_def multiLogicalQec from "FormalRV/Examples/ResourceComposition/MultiLogical.qec"
artifact_qec_def multiLogicalTarget := ArtifactRead.target multiLogicalQec
passes_body_def multiLogicalBody := sourceBody multiLogicalQppm

theorem multiLogical_target : ArtifactRead.target multiLogicalQec = some multiLogicalTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars multiLogicalQec
  simp only [String.toList_ofList]
  decide +kernel

theorem multiLogical_source : sourceBody multiLogicalQppm = some multiLogicalBody := by
  unfold sourceBody ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars
    multiLogicalQppm
  simp only [String.toList_ofList]
  decide +kernel

theorem multiLogical_valid : validateTarget multiLogicalBody multiLogicalTarget = true := by decide +kernel

/-- All fifteen printed bodies are validated. -/
theorem all_valid : [validateTarget pauliBody pauliTarget, validateTarget pauliSeqBody pauliSeqTarget, validateTarget pauliLoopBody pauliLoopTarget, validateTarget pauliCondBody pauliCondTarget, validateTarget djBody djTarget, validateTarget zzMergeBody zzMergeTarget, validateTarget loopMergeBody loopMergeTarget, validateTarget encodedBody encodedTarget, validateTarget generalCodeBody generalCodeTarget, validateTarget artifactLoopBody artifactLoopTarget, validateTarget measurementBody measurementTarget, validateTarget repeatPrepBody repeatPrepTarget, validateTarget guardedPrepBody guardedPrepTarget, validateTarget guardedOverwriteBody guardedOverwriteTarget, validateTarget multiLogicalBody multiLogicalTarget].all id = true := by
  simp only [pauli_valid, pauliSeq_valid, pauliLoop_valid, pauliCond_valid, dj_valid, zzMerge_valid, loopMerge_valid, encoded_valid, generalCode_valid, artifactLoop_valid, measurement_valid, repeatPrep_valid, guardedPrep_valid, guardedOverwrite_valid, multiLogical_valid] ; rfl

#verify_clean all_valid

end FormalRV.CompilerArtifactTests.PassesLayoutValidation
