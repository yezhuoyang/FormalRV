import FormalRV.Compile.NativePlan.NativePlanPortBounds
import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Code.CodeSelection
import FormalRV.Compile.NativePlan.EmittedExtraction
import FormalRV.Compile.NativePlan.NativePlanRecursion
import FormalRV.Compile.Admission.QecGlobalCapacity
import FormalRV.Compile.Admission.QecDataCapacity

/-!
# Native plan tied to its source and emitted text

This module associates a finite native-plan certificate with its actual source and emitted text
(`Certificate`). The source is independently parsed; every significant QEC line is checked against the
existing total renderer (`Certificate.target_lines`), so two certificates for the same target file have the
same significant text (`Certificate.same_surface`), and every admitted file carries the shared scalar-scope
invariant (`Certificate.scalar_scope`). The refinements `SelectedCertificate`, `ExtractionCertificate`,
`RecursionCertificate`, `CapacityCertificate` and `DataCertificate` add the code selection, extraction,
recursion, capacity and data-width gates. This binds the plan checks to the artifact; it does not by itself
prove whole-program resource composition or arbitrary OCaml execution.
-/

namespace FormalRV.Compile.NativePlanArtifact
open FormalRV.QParamQEC.Syntax NativeLoweringPlan

structure Certificate (sourceText targetText : String) (source : SourceFile) (target : File)
    (plans : List (Option String × Plan)) : Prop where
  sourceParsed : ArtifactRead.source sourceText = some source
  targetPrinted : ArtifactSurface.checkTarget targetText target = true
  planChecked : NativePlanPortBounds.checkFile source target plans = true

theorem Certificate.target_lines (c : Certificate sourceText targetText source target plans) :
    ArtifactSurface.significantLines targetText = ArtifactSurface.targetLines target :=
  ArtifactSurface.checkTarget_sound _ _ c.targetPrinted

theorem Certificate.same_surface
    (c : Certificate sourceText targetText source target plans)
    (other : Certificate otherSource otherText otherAST target otherPlans) :
    ArtifactSurface.significantLines targetText = ArtifactSurface.significantLines otherText :=
  c.target_lines.trans other.target_lines.symm

#verify_clean Certificate.target_lines
#verify_clean Certificate.same_surface

/-- Every admitted file carries the shared scalar-scope invariant for its program and
all gadget bodies, including compiler-generated control binders. -/
theorem Certificate.scalar_scope (c : Certificate sourceText targetText source target plans) :
    QecScalarScope.Scoped target.gadgets target.params target.body ∧
      ∀ g ∈ target.gadgets,
        QecScalarScope.Scoped target.gadgets
          (QecCallProjection.scalarNames g.gformals ++ target.params) g.gbody := by
  have h := c.planChecked
  simp only [NativePlanPortBounds.checkFile, NativePlanAllocation.checkFile,
    NativePlanRecords.checkFile, NativePlanOperands.checkFile, NativePlanHeaders.checkFile,
    NativePlanCalls.checkFile, NativePlanMeasurements.checkFile, NativePlanReservations.checkFile,
    Bool.and_eq_true] at h
  exact QecScalarScope.every_declared_body
    (NativePlanCoverage.file_scope h.1.1.1.1.1.1.1.1).2.2

#verify_clean Certificate.scalar_scope

structure SelectedCertificate (sourceText targetText : String) (source : SourceFile)
    (target : File) (plans : List (Option String × Plan))
    extends Certificate sourceText targetText source target plans : Prop where
  codeSelected : CodeSelection.check source target = true

theorem SelectedCertificate.selected_code
    (c : SelectedCertificate sourceText targetText source target plans) :
    ∃ code, CodeSelection.resolve source = some code ∧ target.codes = [code] :=
  CodeSelection.check_sound c.codeSelected

#verify_clean SelectedCertificate.selected_code

structure ExtractionCertificate (sourceText targetText : String) (source : SourceFile)
    (target : File) (plans : List (Option String × Plan)) : Prop
    extends SelectedCertificate sourceText targetText source target plans where
  extractionChecked : EmittedExtraction.checkFile target = true

theorem ExtractionCertificate.extraction_code
    (c : ExtractionCertificate sourceText targetText source target plans)
    (member : Stmt.extract rounds (some site) ∈ EmittedExtraction.allStatements target) :
    ∃ code, CodeSelection.resolve source = some code ∧
      EmittedExtraction.siteCheck code rounds site = true := by
  obtain ⟨code, resolved, selected⟩ := c.toSelectedCertificate.selected_code
  exact ⟨code, resolved, EmittedExtraction.file_site c.extractionChecked selected member⟩

#verify_clean ExtractionCertificate.extraction_code

structure RecursionCertificate (sourceText targetText : String) (source : SourceFile)
    (target : File) (plans : List (Option String × Plan)) : Prop
    extends ExtractionCertificate sourceText targetText source target plans where
  recursionChecked : NativePlanRecursion.checkFile source plans = true

def RecursionCertificate.report
    {report : RecursiveResourceCheck.Report}
    (c : RecursionCertificate sourceText targetText source target plans)
    (member : report ∈ NativePlanRecursion.reports plans) :
    NativePlanRecursion.Certificate source report :=
  NativePlanRecursion.ofAccepted c.recursionChecked member

#verify_clean RecursionCertificate.report

structure CapacityCertificate (sourceText targetText : String) (source : SourceFile)
    (target : File) (plans : List (Option String × Plan)) : Prop
    extends RecursionCertificate sourceText targetText source target plans where
  capacityChecked : QecGlobalCapacity.checkFile target = true

theorem CapacityCertificate.dimensions
    (c : CapacityCertificate sourceText targetText source target plans) :
    QecGlobalCapacity.Safe (QecGlobalCapacity.capacities target) target.gadgets target.body ∧
      ∀ g ∈ target.gadgets,
        QecGlobalCapacity.Safe (QecGlobalCapacity.capacities target) target.gadgets g.gbody :=
  QecGlobalCapacity.file_safe c.capacityChecked

#verify_clean CapacityCertificate.dimensions

structure DataCertificate (sourceText targetText : String) (source : SourceFile)
    (target : File) (plans : List (Option String × Plan)) : Prop
    extends CapacityCertificate sourceText targetText source target plans where
  dataChecked : QecDataCapacity.checkFile target = true

theorem DataCertificate.data_width
    (c : DataCertificate sourceText targetText source target plans) :
    ∃ resolved count, QecDataCapacity.admit target = some resolved ∧
      resolved.blocks = some count := QecDataCapacity.checked c.dataChecked

#verify_clean DataCertificate.data_width
end FormalRV.Compile.NativePlanArtifact
