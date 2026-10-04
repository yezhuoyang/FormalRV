import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Compile.Code.CodeRankCertificate
import FormalRV.Examples.CompilerExport.ArtifactFixtures
import FormalRV.Examples.CompilerExport.ArtifactParsedFixtures

/-!
The seventh production artifact pair: a source that DECLARES its own code — the [[5,1,3]]
code, every generator a mixed row — in the `.qec` `codes:` grammar, and selects it by name.
The raw bytes are read by the independent Lean reader, associated with the OCaml export,
checked as a stabilizer code with a kernel-checked rank certificate, and structurally
translation-validated. Mutations of a letter, a sign, the selection, or the declared rows
are refused. This is the M1 "executable declaration" endpoint; the quantum endpoint for a
non-CSS code still needs the general encoder/rank bridge of the same milestone.
-/

namespace FormalRV.CompilerArtifactTests.GeneralCodeControls

open FormalRV.Compile
open ArtifactText
open FormalRV.QParamQEC.Syntax
open CodeInterpretation
open CodeRankCertificate

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ArtifactGeneralCode.qppm"
artifact_text_def targetBytes from "compiler/test/fixtures/translation/ArtifactGeneralCode.qec"

theorem source_bytes_fresh : some sourceBytes = GeneralCode.sourceText := by rfl
theorem target_bytes_fresh : targetBytes = GeneralCode.qecText := by rfl

/-- The independent reader reads the raw source, `codes:` block included. -/
theorem source_read : ArtifactRead.source sourceBytes = some Parsed.GeneralCode.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some Parsed.GeneralCode.target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  rfl

/-- The independently read source AST is the OCaml-exported one, `codes` included. The target
reader reconstructs printer-erased metadata, so only its printed content is compared here. -/
theorem parsed_source_is_exported : Parsed.GeneralCode.source = GeneralCode.source := by rfl
theorem parsed_target_declares_exported_code :
    Parsed.GeneralCode.target.codes = GeneralCode.target.codes ∧
    Parsed.GeneralCode.target.progFormals = GeneralCode.target.progFormals ∧
    Parsed.GeneralCode.target.mergedDecls = GeneralCode.target.mergedDecls := by decide

theorem source_associated : ArtifactSurface.checkSource sourceBytes GeneralCode.source = true := by
  unfold ArtifactSurface.checkSource ArtifactSurface.significantChars
  delta sourceBytes
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem target_associated : ArtifactSurface.checkTarget targetBytes GeneralCode.target = true := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta targetBytes
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, String.join, String.intercalate, List.foldl,
    String.toList_append, GeneralCode.target]
  all_goals rfl

/-- Both files carry exactly the declared five-qubit code, and it is a checked stabilizer code. -/
theorem declared_code_is_five_qubit :
    GeneralCode.source.codes = [fiveQubit] ∧ GeneralCode.target.codes = [fiveQubit] := by decide
theorem declared_code_not_css :
    fiveQubit.stabs.all (fun row ↦ row.uniformKind.isNone) = true := by decide
theorem declared_code_checked : checkCode fiveQubit = true := five_qubit_checked

def unitVector (n index : Nat) : BinaryVector n := fun j ↦ if j.val = index then 1 else 0

/-- Symplectic pivots: bit 6 (Z on qubit 1) is only in row 0, bit 4 (X on qubit 4) only in
row 1, bit 2 (X on qubit 2) only in row 2, bit 5 (Z on qubit 0) only in row 3. -/
def fiveQubitWitness : Witness fiveQubit where
  rank := 4
  basisIndex := id
  dual i := unitVector 5 (![6, 4, 2, 5] i)
  coefficients i j := if i = j then 1 else 0

theorem five_qubit_rank_accepts : check fiveQubit fiveQubitWitness = true := by decide +kernel

def fiveQubitCertificate : Certificate fiveQubit := ⟨fiveQubitWitness, five_qubit_rank_accepts⟩

theorem five_qubit_actual_rank : Module.finrank (ZMod 2) (stabilizerSpan fiveQubit) = 4 :=
  fiveQubitWitness.finrank fiveQubitCertificate.valid

theorem five_qubit_logical_count :
    fiveQubit.n - Module.finrank (ZMod 2) (stabilizerSpan fiveQubit) = 1 :=
  fiveQubitCertificate.logical_count

/-- The structural translation-validation certificate the `--certificate` export emits. -/
theorem translation_validated :
    ValidationTraversal.checkFile GeneralCode.source GeneralCode.target {} = true := by
  decide +kernel

/-- Mutations: a flipped sign or a changed letter in the target no longer matches the export. -/
theorem flipped_sign_refused :
    ArtifactSurface.checkTarget
      (ArtifactSurface.replaceText targetBytes "stab    X[0]Z[1]Z[2]X[3]" "stab    -X[0]Z[1]Z[2]X[3]")
      GeneralCode.target = false := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta targetBytes
  simp only [String.toList_ofList, String.toList_append]
  rfl

theorem changed_letter_refused :
    ArtifactSurface.checkTarget
      (ArtifactSurface.replaceText targetBytes "stab    X[0]Z[1]Z[2]X[3]" "stab    X[0]X[1]Z[2]X[3]")
      GeneralCode.target = false := by
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars ArtifactSurface.replaceText
  delta targetBytes
  simp only [String.toList_ofList, String.toList_append]
  rfl

/-- A changed letter reads as a declaration whose rows anticommute: not a stabilizer code. -/
theorem changed_letter_is_not_a_code :
    (ArtifactRead.target
      (ArtifactSurface.replaceText targetBytes "stab    X[0]Z[1]Z[2]X[3]" "stab    X[0]X[1]Z[2]X[3]")).map
      (fun t ↦ t.codes.all checkCode) = some false := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
    ArtifactSurface.replaceText
  simp only [String.toList_ofList]
  decide +kernel

/-- The source's declared rows must be repeated exactly by the target. -/
theorem declared_rows_must_match_target :
    ValidationTraversal.checkFile
      { GeneralCode.source with codes := [{ fiveQubit with
          stabs := ⟨true, [(0, .x), (1, .z), (2, .z), (3, .x)]⟩ :: fiveQubit.stabs.tail }] }
      GeneralCode.target {} = false := by
  decide +kernel

/-- The selection must name the declared code. -/
theorem selection_must_name_declared_code :
    ValidationTraversal.checkFile { GeneralCode.source with codeDecl := some ("steane", 3) }
      GeneralCode.target {} = false := by
  decide +kernel

/-- A declared block with no selection is refused. -/
theorem declaration_needs_selection :
    ValidationTraversal.checkFile { GeneralCode.source with codeDecl := none }
      GeneralCode.target {} = false := by
  decide +kernel

#verify_clean source_bytes_fresh
#verify_clean target_bytes_fresh
#verify_clean source_read
#verify_clean target_read
#verify_clean parsed_source_is_exported
#verify_clean parsed_target_declares_exported_code
#verify_clean source_associated
#verify_clean target_associated
#verify_clean declared_code_is_five_qubit
#verify_clean declared_code_not_css
#verify_clean declared_code_checked
#verify_clean five_qubit_rank_accepts
#verify_clean five_qubit_actual_rank
#verify_clean five_qubit_logical_count
#verify_clean translation_validated
#verify_clean flipped_sign_refused
#verify_clean changed_letter_refused
#verify_clean changed_letter_is_not_a_code
#verify_clean declared_rows_must_match_target
#verify_clean selection_must_name_declared_code
#verify_clean declaration_needs_selection

end FormalRV.CompilerArtifactTests.GeneralCodeControls
