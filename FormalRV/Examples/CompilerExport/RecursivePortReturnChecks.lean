import FormalRV.Compile.Lowering.Scoped.Recursive.RecursivePortReturnHistory
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveStubReturn
import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.RecursivePortRewriteFixture

/-! Check actual recursive CCZ delivery, guarded partial overwrite and definite restoration.
The finite native examples instantiate the generic port-history theorem using checker-produced
replay, not a supplied history. This does not claim uniform recursive compiler completeness. -/
namespace FormalRV.CompilerExportTests.RecursivePortReturnChecks

open FormalRV.Compile
open RecursivePortRewriteFixture (source)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/RecursivePortRewrite.qppm"
artifact_text_def targetBytes from
  "FormalRV/Examples/CompilerExport/RecursivePortRewriteFixture.qec"
artifact_qec_def target := ArtifactRead.target targetBytes

theorem source_read : ArtifactRead.source sourceBytes = some source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem explicit_skip_read : ArtifactRead.readTargetBlock 2 2 0 [] [(2, "skip".toList)] =
    some ([.skip], [], []) := rfl

theorem malformed_skip_refused :
    (ArtifactRead.readTargetBlock 2 2 0 [] [(2, "skip garbage".toList)]).isNone = true := by
  decide +kernel

def env (n : Nat) : TranslationValidation.Environment := { vars := [("n", n)] }

def decoding (n : Nat) := GuardedTargetExecution.expand target.gadgets 256 (n + 1)
  (CheckedExecution.targetContext (env n)) target.body.spine

theorem decoded (n : Fin 3) : (decoding n).toOption.isSome = true := by
  revert n
  decide +kernel

def tree (n : Fin 3) := (decoding n).toOption.get (decoded n)

def expanded (n : Nat) := SourceExecution.expand source.gadgets (n + 1)
  (CheckedExecution.sourceContext (env n)) (source.progBody.getD .nop)

def candidate (n : Fin 3) := SparseReplay.certifyAll target.codes[0] target.mergedDecls
  [DynamicFileStructure.initialCursor (env n)] (expanded n) (tree n)

theorem accepted (n : Fin 3) : (candidate n).isSome = true := by
  revert n
  decide +kernel

def receipt (n : Fin 3) := (candidate n).get (accepted n)

theorem active_ports (n : Fin 3) : ∀ c ∈ (receipt n).after,
    c.reserved = 7 * ((n : Nat) + 1) ∧
    c.addressing.ancilla 7 = some ("LogicalAncilla", 7 * (n : Nat) + 4, 0) ∧
    c.addressing.ancilla 8 = some ("LogicalAncilla", 7 * (n : Nat) + 5, 0) ∧
    c.addressing.ancilla 9 = some ("LogicalAncilla", 7 * (n : Nat) + 6, 0) := by
  revert n
  decide +kernel

theorem inferred_ports :
    (SourceEffects.body (EffectInference.lookup (EffectInference.infer source.gadgets))
      (source.progBody.getD .nop)).ports = true := by decide +kernel

theorem history_from_actual_files (n : Fin 3) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above depth : Nat) (older : List ScopedPortRelocation.Export) :
    ScopedPortHistory.Branches (env n) offset above older
      (⟨.barrier none, depth⟩ :: older) [DynamicFileStructure.initialCursor (env n)]
      (receipt n).after := by
  simpa only [RecursivePortReturnHistory.returned, inferred_ports, ↓reduceIte] using!
    RecursivePortReturnHistory.certified (env n) offset above depth older (receipt n)

theorem joint_return_from_actual_files (n : Fin 3)
    (earlier : RecursiveRecordSummary.Summary) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above depth : Nat) (older : List ScopedPortRelocation.Export) :
    ∀ output ∈ (receipt n).after,
      RecursiveRecordExtension.Extension (env n) earlier
        (.seq earlier (RecursiveReturnHistory.summary
          (SourceEffects.body (EffectInference.lookup (EffectInference.infer source.gadgets))
            (source.progBody.getD .nop))))
        (DynamicFileStructure.initialCursor (env n)).records output.records ∧
      ScopedPortHistory.Relates (env n) offset above older
        (⟨.barrier none, depth⟩ :: older) (DynamicFileStructure.initialCursor (env n)) output := by
  intro output present
  obtain ⟨input, member, records, ports⟩ := RecursiveStubReturn.certified (env n)
    (EffectInference.infer source.gadgets) (EffectInference.infer_checked _)
    earlier offset above depth older (receipt n) output present
  obtain rfl := List.mem_singleton.mp member
  exact ⟨records, by simpa only
    [RecursivePortReturnHistory.returned, inferred_ports, ↓reduceIte] using! ports⟩

#verify_clean source_read
#verify_clean target_read
#verify_clean explicit_skip_read
#verify_clean malformed_skip_refused
#verify_clean decoded
#verify_clean accepted
#verify_clean active_ports
#verify_clean inferred_ports
#verify_clean history_from_actual_files
#verify_clean joint_return_from_actual_files

end FormalRV.CompilerExportTests.RecursivePortReturnChecks
