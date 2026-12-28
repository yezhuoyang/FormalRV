import FormalRV.Compile.NativePlan.NativeLocalContracts
import FormalRV.Compile.NativePlan.Resource.NativeResourceGraph

/-!
# Public family endpoint of native plan admission

This module is the public family endpoint: D1/D2 artifact admission and D3 allocation use identical
objects. `Admission` lists the only source associations, the existing exact, formal-renaming and
normalization gates, and `certify` builds a `Certificate` that pairs the admission with the
allocation certificate of `NativeResourceGraph`. Its projections `Certificate.source_parsed`,
`Certificate.source_association`, `Certificate.target_lines`, `Certificate.local_contracts`,
`Certificate.selected_code`, `Certificate.resources` and `Certificate.physical_storage` give the
admitted facts. No resource inequality, graph closure or per-example allocation proof is an input.
-/

namespace FormalRV.Compile.NativeFamilyArtifact
open FormalRV.QParamQEC.Syntax NativeLoweringPlan TranslationValidation

inductive Admission (sourceText targetText : String) :
    SourceFile → SourceFile → File → List (Option String × Plan) → Prop where
  | exact (checked : NativePlanArtifact.DataCertificate sourceText targetText source target plans) :
      Admission sourceText targetText source source target plans
  | renamed (checked : NativeScopedArtifact.DataCertificate
      sourceText targetText source normalized target plans) :
      Admission sourceText targetText source normalized target plans
  | normalized (checked : NativeScopedArtifact.NormalizedDataCertificate
      sourceText targetText source normalized target plans) :
      Admission sourceText targetText source normalized target plans

def configuration (normalized : SourceFile) (target : File)
    (plans : List (Option String × Plan)) (code : CodeBlock) (df lf : String) :
    NativeResourceGraph.Config :=
  ⟨normalized, target, plans, none, df, lf, code,
    normalized.params ++ normalized.gadgets.flatMap (·.params)⟩

structure Certificate (sourceText targetText : String) (source normalized : SourceFile)
    (target : File) (plans : List (Option String × Plan)) : Type where
  artifact : Admission sourceText targetText source normalized target plans
  code : CodeBlock
  dataFamily : String
  logicalFamily : String
  allocation : NativeResourceGraph.FileCertificate
    (configuration normalized target plans code dataFamily logicalFamily)

noncomputable def certify
    (artifact : Admission sourceText targetText source normalized target plans) :
    Option (Certificate sourceText targetText source normalized target plans) :=
  match target.codes, target.progFormals with
  | [code], [.fam _ _ df, .fam _ _ lf] =>
    (NativeResourceGraph.certifyFile (configuration normalized target plans code df lf)).map
      fun allocation ↦ ⟨artifact, code, df, lf, allocation⟩
  | _, _ => none

theorem Certificate.source_parsed
    (c : Certificate sourceText targetText source normalized target plans) :
    ArtifactRead.source sourceText = some source := by
  cases c.artifact with
  | exact h => exact h.sourceParsed
  | renamed h => exact h.sourceParsed
  | normalized h => exact h.sourceParsed

theorem Certificate.source_association
    (c : Certificate sourceText targetText source normalized target plans) :
    source = normalized ∨ SourceFormalRenaming.checkFile source normalized = true ∨
      SourceNormalization.checkFile source normalized = true := by
  cases c.artifact with
  | exact h => exact Or.inl rfl
  | renamed h => exact Or.inr (Or.inl h.sourceScoped)
  | normalized h => exact Or.inr (Or.inr h.sourceScoped)

theorem Certificate.target_lines
    (c : Certificate sourceText targetText source normalized target plans) :
    ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target := by
  apply ArtifactSurface.checkTarget_sound
  cases c.artifact with
  | exact h => exact h.targetPrinted
  | renamed h => exact h.targetPrinted
  | normalized h => exact h.targetPrinted

theorem Certificate.local_contracts
    (c : Certificate sourceText targetText source normalized target plans) :
    NativeLocalContracts.Contract source normalized target plans := by
  cases c.artifact with
  | exact h => exact h.local_contracts
  | renamed h => exact h.local_contracts
  | normalized h => exact h.local_contracts

theorem Certificate.selected_code
    (c : Certificate sourceText targetText source normalized target plans) :
    CodeSelection.resolve source = some c.code ∧ target.codes = [c.code] := by
  have selected : CodeSelection.check source target = true := by
    cases c.artifact with
    | exact h => exact h.codeSelected
    | renamed h => exact h.codeSelected
    | normalized h => exact h.codeSelected
  obtain ⟨code, resolved, codes⟩ := CodeSelection.check_sound selected
  have equal : code = c.code := by simpa using! codes.symm.trans c.allocation.selected
  exact ⟨equal ▸ resolved, c.allocation.selected⟩

theorem Certificate.resources
    (c : Certificate sourceText targetText source normalized target plans)
    (env : Environment) (family : env.dataFamily = c.dataFamily)
    (result : TargetDerivationProducer.Certificate target.gadgets budget fuel
      { environment := env, logicalFamily := c.logicalFamily } target.body.spine) :
    ReservationTraversal.Derivation {} result.tree
      ⟨env.eval c.allocation.physical, env.eval c.allocation.classical,
        env.eval c.allocation.classical, env.eval c.allocation.logical⟩ :=
  c.allocation.resources env family result

theorem Certificate.physical_storage
    (c : Certificate sourceText targetText source normalized target plans)
    (env : Environment) (family : env.dataFamily = c.dataFamily)
    (result : TargetDerivationProducer.Certificate target.gadgets budget fuel
      { environment := env, logicalFamily := c.logicalFamily } target.body.spine) :
    let data := c.code.n * env.eval c.allocation.blocks
    let encoded := c.code.n * env.eval c.allocation.logical
    let bands := DynamicFileScope.collect (GuardedTargetExecution.atoms result.tree)
    ReservationTraversal.Window 0 (data + encoded + env.eval c.allocation.physical)
      ([(0, data)] ++ bands.logical.map (QecPhysicalCapacity.expandBand data c.code.n) ++
        bands.physical.map (QecPhysicalCapacity.expandBand (data + encoded) 1)) :=
  c.allocation.physical_storage env family result

#verify_clean certify
#verify_clean Certificate.source_parsed
#verify_clean Certificate.source_association
#verify_clean Certificate.target_lines
#verify_clean Certificate.local_contracts
#verify_clean Certificate.selected_code
#verify_clean Certificate.resources
#verify_clean Certificate.physical_storage
end FormalRV.Compile.NativeFamilyArtifact
