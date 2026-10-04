import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Execution.TargetExecution
import FormalRV.Examples.CompilerExport.DescendingRecordReadFixture

/-! The native descending-reader regression: the emitted selector names the measurement
record of the corresponding source iteration, for every loop length and every executed trip.
This checks record selection, not whole-file quantum completeness. -/
namespace FormalRV.CompilerExportTests.DescendingRecordRead

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open TranslationValidation
open FormalRV.QEC.Parametric (IdxExpr)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/DescendingRecordRead.qppm"
artifact_text_def targetBytes from
  "FormalRV/Examples/CompilerExport/DescendingRecordReadFixture.qec"
artifact_qec_def target := ArtifactRead.target targetBytes

theorem source_read :
    ArtifactRead.source sourceBytes = some DescendingRecordReadFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

def consumer : Option (IdxExpr × IdxExpr × CSel) :=
  match target.body.spine.getD 1 .skip with
  | .forRange "rv_d1" (.lit 0) (.var "n")
      (.forRange "j" lo hi (.stmt (.condFrame [selector] _))) => some (lo, hi, selector)
  | _ => none

theorem consumer_present : consumer.isSome = true := by decide +kernel

def selected := consumer.get consumer_present

def producer := readPrefix
  (match target.gadgets[0].gbody with | .forRange _ _ _ body => body.spine | _ => [])

theorem producer_present : producer.isSome = true := by decide +kernel

def measurement := (producer.get producer_present).1

def environment (n k : Nat) : Environment := { vars := [("rv_d1", k), ("n", n)] }

theorem descending_bounds (n k : Nat) :
    (environment n k).eval selected.1 = n - 1 - k ∧
    (environment n k).eval selected.2.1 = n - 1 - k + 1 := by
  constructor <;> rfl

/-- The range premise omitted by OCaml is valid for every actually executed descending trip. -/
theorem producer_trip_available (n k : Nat) (executed : k < n) : n - 1 - k < n := by
  omega

theorem selected_record (n k : Nat) :
    let j := n - 1 - k
    let ctx : TargetExecution.Context :=
      { environment := { vars := [("j", j), ("n", n)] } }
    ctx.selector selected.2.2 =
      .ok (measurement.merged.mout.at { vars := [("i", j), ("W", n)] }) := by
  change Except.ok (0 + (n - 1 - k) * 2, 0 + ((n - 1 - k) * 2 + 2)) =
    Except.ok ((n - 1 - k) * 2, (n - 1 - k) * 2 + 2)
  simp only [Nat.zero_add]

theorem exact_record (n k : Nat) :
    measurement.merged.mout.at { vars := [("i", n - 1 - k), ("W", n)] } =
      ((n - 1 - k) * 2, (n - 1 - k) * 2 + 2) := by
  rfl

theorem distinct_records (a b : Nat) (different : a ≠ b) :
    disjoint (measurement.merged.mout.at { vars := [("i", a)] })
      (measurement.merged.mout.at { vars := [("i", b)] }) := by
  change a * 2 + 2 ≤ b * 2 ∨ b * 2 + 2 ≤ a * 2
  omega

#verify_clean source_read
#verify_clean target_read
#verify_clean consumer_present
#verify_clean producer_present
#verify_clean descending_bounds
#verify_clean producer_trip_available
#verify_clean selected_record
#verify_clean exact_record
#verify_clean distinct_records

end FormalRV.CompilerExportTests.DescendingRecordRead
