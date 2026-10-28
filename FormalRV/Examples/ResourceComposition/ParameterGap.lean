import FormalRV.Compile.NativePlan.Resource.NativeResourceAudit
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Target.TargetComposition
import FormalRV.Examples.CompilerExport.ParameterGapFixture

/-!
# Resource admission for the parameter-choice file

This module gives uniform resource admission for the actual parameter-choice file. Both branch slots
are reserved, but only one is decoded (`tree`, `decoding`), and the later preparation must still use
slot 2: `resources`, `header`, `accepted` and `files` hold for every `n`, and
`missing_reserved_slot_rejected` refuses a file without the reserved slot.
-/

namespace FormalRV.Examples.ResourceComposition.ParameterGap
open FormalRV.Compile TranslationValidation FormalRV.QParamQEC.Syntax
open ReservationTraversal (Bases Ordered Window Windows Derivation)
open GuardedTargetExecution (Action)
open FormalRV.CompilerExportTests.ParameterGapFixture (source)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ParameterGap.qppm"
artifact_text_def targetBytes from "FormalRV/Examples/CompilerExport/ParameterGapFixture.qec"
artifact_qec_def target := ArtifactRead.target targetBytes

theorem source_read : ArtifactRead.source sourceBytes = some source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

def env (n : Nat) : Environment := { vars := [("n", n)] }
def protocol := ((readPrefix (target.body.spine.drop 4)).get (by decide)).1
def first : Action := .seq (.atom (.preparation .tState "LogicalAncilla" (0, 1))) .skip
def second : Action := .seq (.atom (.preparation .yState "LogicalAncilla" (1, 2))) .skip
def tree (n : Nat) : Action :=
  .seq (GuardedTargetExecution.sequence ((List.range (1 - (1 - (1 - n)))).map (fun _ ↦ first)))
    (.seq (GuardedTargetExecution.sequence ((List.range (1 - (1 - n))).map (fun _ ↦ second)))
      (.seq (.atom (.preparation .tState "LogicalAncilla" (2, 3)))
        (.seq (.atom (.measurement (env n)
          (({} : ValidationTraversal.CallFrame).protocol "LogicalAncilla" protocol))) .skip)))

def decoding (n fuel : Nat) : TargetComposition.Derivation target.gadgets 16 fuel
    { environment := env n } target.body.spine (tree n) := by
  apply TargetComposition.Derivation.range (fun _ ↦ first)
  · intro i hi
    exact .preparation rfl .nil
  · apply TargetComposition.Derivation.range (fun _ ↦ second)
    · intro i hi
      exact .preparation rfl .nil
    · exact .preparation rfl (.protocol protocol .nil)

def slot (n : Nat) : Bases := { logical := n }
def finish : Bases := ⟨3, 2, 0, 3⟩

theorem resources (n : Nat) : Derivation {} (tree n) finish := by
  refine .seq (middle := slot 1) ?_ (.seq (middle := slot 2) ?_
    (.seq (middle := slot 3) (.atom ?_) (.seq (.atom ?_) (.skip _))))
  · apply ReservationTraversal.optional _ (by omega) (by decide) (fun _ ↦ first)
    intro i hi
    exact .seq (.atom (by decide)) (.skip _)
  · apply ReservationTraversal.optional _ (by omega) (by decide) (fun _ ↦ second)
    intro i hi
    exact .seq (.atom (by decide)) (.skip _)
  · decide
  · change Windows (slot 3) finish
      ⟨[(0, 1), (1, 3), (3, 3)], [(0, 2)], [(0, 0)], []⟩
    decide

def code := target.codes.head (by decide)

theorem header (n : Nat) : ValidationTraversal.validateHeader source target (env n) =
    .ok ⟨code, source.progBody.getD .nop, 0, 3⟩ := by cbv

theorem accepted (n fuel : Nat) : (NativeResourceAudit.certify source target (env n) 16 fuel).isOk =
    true := by
  apply NativeResourceAudit.complete (header n) rfl rfl (decoding n fuel).expands (resources n)
  change Ordered finish ⟨3, 2, 2, 3⟩
  decide

/-- The result refers to the independently read source and emitted file at every parameter. -/
theorem files (n fuel : Nat) :
    ArtifactRead.source sourceBytes = some source ∧ ArtifactRead.target targetBytes = some target ∧
      (NativeResourceAudit.certify source target (env n) 16 fuel).isOk = true :=
  ⟨source_read, target_read, accepted n fuel⟩

def tooSmall : File := { target with progFormals :=
  [.fam "Surface" (.lit 0) "LogicData", .fam "Surface" (.lit 2) "LogicalAncilla"] }

theorem missing_reserved_slot_rejected :
    (NativeResourceAudit.certify source tooSmall (env 0) 16 0).isOk = false ∧
      (NativeResourceAudit.certify source tooSmall (env 1) 16 0).isOk = false := by
  decide +kernel

#verify_clean source_read
#verify_clean target_read
#verify_clean decoding
#verify_clean resources
#verify_clean header
#verify_clean accepted
#verify_clean files
#verify_clean missing_reserved_slot_rejected
end FormalRV.Examples.ResourceComposition.ParameterGap
