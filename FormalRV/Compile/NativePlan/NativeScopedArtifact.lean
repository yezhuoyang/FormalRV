import FormalRV.Compile.NativePlan.Resource.NativeResourceAudit
import FormalRV.Compile.Source.SourceFormalRenaming
import FormalRV.Compile.Source.SourceNormalization

/-!
# Source-scope pass before the native passes

This module runs the checked source-scope pass followed by the existing native lowering passes:
`CheckedData` adds a source scope check to the parsed source, printed target and native plan checks,
with the instances `DataCertificate` (formal renaming) and `NormalizedDataCertificate`
(normalization), and `CheckedArtifact` and `certifyArtifact` add the `NativeResourceAudit`
allocation certificate. Original source parsing and emitted target text remain mandatory, and
resource checks use the same normalized source and target objects as the native passes. This keeps
the exact-source certificate API and makes the additional pass explicit for inputs that need it.
-/

namespace FormalRV.Compile.NativeScopedArtifact
open FormalRV.QParamQEC.Syntax NativeLoweringPlan TranslationValidation

structure CheckedData (scopeCheck : SourceFile → SourceFile → Bool)
    (sourceText targetText : String) (source normalized : SourceFile)
    (target : File) (plans : List (Option String × Plan)) : Prop where
  sourceParsed : ArtifactRead.source sourceText = some source
  sourceScoped : scopeCheck source normalized = true
  targetPrinted : ArtifactSurface.checkTarget targetText target = true
  planChecked : NativePlanPortBounds.checkFile normalized target plans = true
  codeSelected : CodeSelection.check source target = true
  extractionChecked : EmittedExtraction.checkFile target = true
  recursionChecked : NativePlanRecursion.checkFile normalized plans = true
  capacityChecked : QecGlobalCapacity.checkFile target = true
  dataChecked : QecDataCapacity.checkFile target = true

abbrev DataCertificate := CheckedData SourceFormalRenaming.checkFile

abbrev NormalizedDataCertificate := CheckedData SourceNormalization.checkFile

theorem NormalizedDataCertificate.source_header
    (c : NormalizedDataCertificate sourceText targetText source normalized target plans) :
    { normalized with gadgets := source.gadgets, progBody := source.progBody } = source :=
  SourceNormalization.public_header c.sourceScoped

theorem NormalizedDataCertificate.source_program
    (c : NormalizedDataCertificate sourceText targetText source normalized target plans)
    (original : source.progBody = some p) (renamed : normalized.progBody = some q) :
    SourceLoopNormalization.check source.params p q = true :=
  SourceNormalization.program c.sourceScoped original renamed

theorem DataCertificate.source_header
    (c : DataCertificate sourceText targetText source normalized target plans) :
    { normalized with gadgets := source.gadgets } = source :=
  SourceFormalRenaming.public_header c.sourceScoped

theorem DataCertificate.source_body
    (c : DataCertificate sourceText targetText source normalized target plans)
    (member : (original, renamed) ∈ source.gadgets.zip normalized.gadgets) :
    renamed.body = original.body.substE
      (SourceFormalRenaming.substitution (SourceFormalRenaming.renames original renamed)) :=
  SourceFormalRenaming.declared_body c.sourceScoped member

theorem DataCertificate.target_lines
    (c : DataCertificate sourceText targetText source normalized target plans) :
    ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target :=
  ArtifactSurface.checkTarget_sound _ _ c.targetPrinted

theorem DataCertificate.dimensions
    (c : DataCertificate sourceText targetText source normalized target plans) :
    QecGlobalCapacity.Safe (QecGlobalCapacity.capacities target) target.gadgets target.body ∧
      ∀ g ∈ target.gadgets,
        QecGlobalCapacity.Safe (QecGlobalCapacity.capacities target) target.gadgets g.gbody :=
  QecGlobalCapacity.file_safe c.capacityChecked

structure CheckedArtifact (scopeCheck : SourceFile → SourceFile → Bool)
    (sourceText targetText : String) (source normalized : SourceFile)
    (target : File) (plans : List (Option String × Plan)) (env : Environment)
    (budget fuel : Nat) where
  artifact : CheckedData scopeCheck sourceText targetText source normalized target plans
  allocation : NativeResourceAudit.Certificate normalized target env budget fuel

abbrev ArtifactCertificate := CheckedArtifact SourceFormalRenaming.checkFile

abbrev NormalizedArtifactCertificate := CheckedArtifact SourceNormalization.checkFile

def certifyArtifact
    (artifact : DataCertificate sourceText targetText source normalized target plans)
    (env : Environment) (budget fuel : Nat) :
    Except String
      (ArtifactCertificate sourceText targetText source normalized target plans env budget fuel) :=
  (NativeResourceAudit.certify normalized target env budget fuel).map fun allocation ↦
    ⟨artifact, allocation⟩

#verify_clean DataCertificate.source_header
#verify_clean DataCertificate.source_body
#verify_clean DataCertificate.target_lines
#verify_clean DataCertificate.dimensions
#verify_clean NormalizedDataCertificate.source_program
#verify_clean NormalizedDataCertificate.source_header
#verify_clean certifyArtifact
end FormalRV.Compile.NativeScopedArtifact
