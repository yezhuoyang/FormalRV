import FormalRV.Compile.NativePlan.NativeLoweringPlan
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactSourceText
import FormalRV.Examples.ResourceComposition.Loop
import FormalRV.Examples.EmittedExtraction.Nested

/-!
# Compact native-plan exports and chunked artifact text

This module checks the compact export format of native lowering plans, as exported by
`compiler/test/export/compact_plan.ml`. For text lengths around the chunk boundaries (0, 255, 256, 257, 511,
512, 513 and 768 characters) it proves that a chunked string literal, its reflected form and the proof
text agree (`same_text`, `same_reflection`, `same_proof_text`). For the plans of `ReservationLoop`,
`RecursiveLoop` and `NestedPortBounds` it proves that the shared and metadata-shared encodings equal the
ordinary one (`same_data`), that the recorded input text is the current fixture (`input_fresh`,
`proof_input_fresh`, `input_lines_checked`, `input_source_checked`), and that the compact source and
target bodies equal the full files (`source_same`, `target_same`). The ordinary plans, source and target
of `ReservationLoop` and `NestedPortBounds` are the ones `ResourceComposition/Loop.lean` and
`EmittedExtraction/Nested.lean` elaborate.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open FormalRV.Compile.NativeLoweringPlan

namespace FormalRV.Examples.CallSummaries.Compact.Text0

def chunked : String := (String.ofList [])

theorem same_text : chunked = "" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := ""

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := ""

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text0

namespace FormalRV.Examples.CallSummaries.Compact.Text255

def chunked : String := (String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10])

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text255

namespace FormalRV.Examples.CallSummaries.Compact.Text256

def chunked : String := (String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945])

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text256

namespace FormalRV.Examples.CallSummaries.Compact.Text257

def chunked : String := ((String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945]) ++ (String.ofList [Char.ofNat 129514]))

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text257

namespace FormalRV.Examples.CallSummaries.Compact.Text511

def chunked : String := ((String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945]) ++ (String.ofList [Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945]))

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text511

namespace FormalRV.Examples.CallSummaries.Compact.Text512

def chunked : String := ((String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945]) ++ (String.ofList [Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514]))

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text512

namespace FormalRV.Examples.CallSummaries.Compact.Text513

def chunked : String := ((String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945]) ++ ((String.ofList [Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514]) ++ (String.ofList [Char.ofNat 10])))

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text513

namespace FormalRV.Examples.CallSummaries.Compact.Text768

def chunked : String := ((String.ofList [Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945]) ++ ((String.ofList [Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514]) ++ (String.ofList [Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10, Char.ofNat 945, Char.ofNat 129514, Char.ofNat 10])))

theorem same_text : chunked = "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n" := by decide +kernel

#verify_clean same_text

artifact_chunked_literal_def reflected := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n"

theorem same_reflection : reflected = chunked := by rfl

#verify_clean same_reflection

artifact_proof_literal_def proofText := "α🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\nα🧪\n"

theorem same_proof_text : proofText = reflected := by
  simp only [proofText, reflected, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean same_proof_text

end FormalRV.Examples.CallSummaries.Compact.Text768

namespace FormalRV.Examples.CallSummaries.Compact.ReservationLoop

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : State := { resources := { syndrome := (.add (.lit 24) (.mul (.var "n") (.lit 24))), physical := (.add (.lit 31) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))), logical := (.add (.lit 1) (.mul (.var "n") (.lit 3))), records := (.add (.lit 6) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "constant or non-affine source slot"), binder := (some ("i", (.lit 0), (.var "n"))), band := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 4)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.uncertain (some (.lit 9)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 8)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 7)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.prepared (.lit 0) (.lit 0) 0)], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 2 }

private noncomputable def nativePlanData2 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.add (.var "i") (.lit 1)), ranc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 31)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.add (.var "i") (.lit 33))) }, rbits := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 8)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.add (.var "i") (.lit 9))) }, rrounds := (.lit 3) }))

private noncomputable def nativePlanData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }] })))

private noncomputable def nativePlanData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 0)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }))))

private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 0)), hi := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 24)) }))))

private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 0)), hi := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 31)) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }]) })))

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }, mcheckAnc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)) }, mout := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 0)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }, mcommuting := true })))

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData8 nativePlanData7)

private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData9 nativePlanData6)

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData10 nativePlanData5)

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData11 nativePlanData4)

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)) }))

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }))

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }))

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData14)

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData13)

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData17 nativePlanData12)

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData18 nativePlanData3)

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 3)) })))

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 3)) }))

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData21 nativePlanData20)

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData22 nativePlanData19)

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.var "n") nativePlanData23)

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData26 nativePlanData25)

private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData27 nativePlanData24)

private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def nativePlanData31 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))

private noncomputable def nativePlanData32 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData33 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData34 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData33 nativePlanData32)

private noncomputable def nativePlanData35 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData34 nativePlanData31)

private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData35 nativePlanData30)

private noncomputable def nativePlanData37 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData36 nativePlanData29)

private noncomputable def nativePlanData38 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def nativePlanData39 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData40 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData41 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData40 nativePlanData39)

private noncomputable def nativePlanData42 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData41 nativePlanData38)

private noncomputable def nativePlanData43 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData42 nativePlanData37)

private noncomputable def nativePlanData44 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData43 nativePlanData28)

private noncomputable def nativePlanData45 : FormalRV.QParamPPM.QParamPPMAST := (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.add (.var "i") (.lit 1)) (.lit 0) (.add (.var "i") (.lit 2)) (.lit 2) (.add (.var "i") (.lit 3)))

private noncomputable def nativePlanData46 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 9), kind := .z, reg := .anc }] { idx := (.lit 1), reg := .c })

private noncomputable def nativePlanData47 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData46 nativePlanData45)

private noncomputable def nativePlanData48 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.lit 7))

private noncomputable def nativePlanData49 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData48 nativePlanData47)

private noncomputable def nativePlanData50 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.var "n") nativePlanData49)

private noncomputable def nativePlanData51 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def nativePlanData52 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData51 nativePlanData50)

private noncomputable def nativePlanData53 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData54 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData53 nativePlanData52)

private noncomputable def nativePlanData55 : State := { resources := { syndrome := (.lit 24), physical := (.lit 31), logical := (.lit 0), records := (.lit 6) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData56 : Plan := (.node { source := nativePlanData53, target := nativePlanData43, before := nativePlanData2, after := nativePlanData55, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData57 : State := { resources := { syndrome := (.lit 24), physical := (.lit 31), logical := (.lit 1), records := (.lit 6) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.prepared (.lit 0) (.lit 0) 0)], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData58 : Plan := (.node { source := nativePlanData51, target := nativePlanData27, before := nativePlanData55, after := nativePlanData57, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData59 : State := { resources := { syndrome := (.lit 24), physical := (.add (.var "i") (.lit 33)), logical := (.lit 3), records := (.add (.var "i") (.lit 9)) }, recordSlots := [("c[1]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 1)), ("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 1 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.prepared (.lit 9) (.lit 2) 1), (.prepared (.lit 8) (.lit 1) 1), (.prepared (.lit 7) (.lit 0) 1), (.uncertain (some (.lit 0)) "loop-carried overwrite requires previous-iteration state selection")], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 2 }

private noncomputable def nativePlanData60 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.uncertain (some (.lit 0)) "loop-carried overwrite requires previous-iteration state selection")], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData61 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.add (.var "i") (.lit 1)), ranc := { lo := (.lit 31), hi := (.add (.var "i") (.lit 33)) }, rbits := { lo := (.lit 8), hi := (.add (.var "i") (.lit 9)) }, rrounds := (.lit 3) }))

private noncomputable def nativePlanData62 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 1 }] })))

private noncomputable def nativePlanData63 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 1 }]) })))

private noncomputable def nativePlanData64 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 1 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData65 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData64 nativePlanData63)

private noncomputable def nativePlanData66 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData65 nativePlanData31)

private noncomputable def nativePlanData67 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData66 nativePlanData30)

private noncomputable def nativePlanData68 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData67 nativePlanData62)

private noncomputable def nativePlanData69 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData42 nativePlanData68)

private noncomputable def nativePlanData70 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData69 nativePlanData61)

private noncomputable def nativePlanData71 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))

private noncomputable def nativePlanData72 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) }))

private noncomputable def nativePlanData73 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData72 nativePlanData71)

private noncomputable def nativePlanData74 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData73 nativePlanData70)

private noncomputable def nativePlanData75 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 3), records := (.lit 0) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.prepared (.lit 9) (.lit 2) 1), (.prepared (.lit 8) (.lit 1) 1), (.prepared (.lit 7) (.lit 0) 1), (.uncertain (some (.lit 0)) "loop-carried overwrite requires previous-iteration state selection")], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData76 : Plan := (.node { source := nativePlanData48, target := nativePlanData73, before := nativePlanData60, after := nativePlanData75, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData77 : State := { resources := { syndrome := (.lit 24), physical := (.lit 31), logical := (.lit 3), records := (.lit 6) }, recordSlots := [("c[1]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 1)), ("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))], recordExports := [{ source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 1 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.prepared (.lit 9) (.lit 2) 1), (.prepared (.lit 8) (.lit 1) 1), (.prepared (.lit 7) (.lit 0) 1), (.uncertain (some (.lit 0)) "loop-carried overwrite requires previous-iteration state selection")], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 2 }

private noncomputable def nativePlanData78 : Plan := (.node { source := nativePlanData46, target := nativePlanData69, before := nativePlanData75, after := nativePlanData77, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData79 : Plan := (.node { source := nativePlanData45, target := nativePlanData61, before := nativePlanData77, after := nativePlanData59, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData80 : Plan := (.node { source := nativePlanData47, target := nativePlanData70, before := nativePlanData75, after := nativePlanData59, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData78, nativePlanData79])

private noncomputable def nativePlanData81 : Plan := (.node { source := nativePlanData49, target := nativePlanData74, before := nativePlanData60, after := nativePlanData59, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData76, nativePlanData80])

private noncomputable def nativePlanData82 : Plan := (.node { source := nativePlanData50, target := nativePlanData24, before := nativePlanData57, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 24), physical := (.add (.sub (.var "n") (.lit 1)) (.lit 33)), logical := (.lit 3), records := (.add (.sub (.var "n") (.lit 1)) (.lit 9)) }), callee := none } [nativePlanData81])

private noncomputable def nativePlanData83 : Plan := (.node { source := nativePlanData52, target := nativePlanData28, before := nativePlanData55, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData58, nativePlanData82])

private noncomputable def nativePlanData84 : Plan := (.node { source := nativePlanData54, target := nativePlanData44, before := nativePlanData2, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData56, nativePlanData83])

def ordinary : List (Option String × Plan) := FormalRV.Examples.ResourceComposition.Loop.plans

noncomputable def shared : List (Option String × Plan) := [(none, nativePlanData84)]

theorem same_data : shared = ordinary := by rfl

#verify_clean same_data

namespace MetadataShared

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : Resources := { syndrome := (.add (.lit 24) (.mul (.var "n") (.lit 24))), physical := (.add (.lit 31) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))), logical := (.add (.lit 1) (.mul (.var "n") (.lit 3))), records := (.add (.lit 6) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) }

private noncomputable def nativePlanData2 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 0))

private noncomputable def nativePlanData3 : RecordExport := { source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "constant or non-affine source slot"), binder := (some ("i", (.lit 0), (.var "n"))), band := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 4)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }, depth := 0 }

private noncomputable def nativePlanData4 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }

private noncomputable def nativePlanData5 : PortExport := (.uncertain (some (.lit 9)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData6 : PortExport := (.uncertain (some (.lit 8)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData7 : PortExport := (.uncertain (some (.lit 7)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData8 : PortExport := (.prepared (.lit 0) (.lit 0) 0)

private noncomputable def nativePlanData9 : State := { resources := nativePlanData1, recordSlots := [nativePlanData2], recordExports := [nativePlanData3, nativePlanData4], ports := [nativePlanData5, nativePlanData6, nativePlanData7, nativePlanData8], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 2 }

private noncomputable def nativePlanData10 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }

private noncomputable def nativePlanData11 : State := { resources := nativePlanData10, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.add (.var "i") (.lit 1)), ranc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 31)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.add (.var "i") (.lit 33))) }, rbits := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 8)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.add (.var "i") (.lit 9))) }, rrounds := (.lit 3) }))

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }] })))

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 0)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }))))

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 0)), hi := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 24)) }))))

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 0)), hi := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 31)) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }]) })))

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }, mcheckAnc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)) }, mout := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 0)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }, mcommuting := true })))

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData17 nativePlanData16)

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData18 nativePlanData15)

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData19 nativePlanData14)

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData20 nativePlanData13)

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)) }))

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }))

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }))

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData24 nativePlanData23)

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData25 nativePlanData22)

private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData26 nativePlanData21)

private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData27 nativePlanData12)

private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 3)) })))

private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 3)) }))

private noncomputable def nativePlanData31 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData30 nativePlanData29)

private noncomputable def nativePlanData32 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData31 nativePlanData28)

private noncomputable def nativePlanData33 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.var "n") nativePlanData32)

private noncomputable def nativePlanData34 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def nativePlanData35 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData35 nativePlanData34)

private noncomputable def nativePlanData37 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData36 nativePlanData33)

private noncomputable def nativePlanData38 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData39 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def nativePlanData40 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))

private noncomputable def nativePlanData41 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData42 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData43 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData42 nativePlanData41)

private noncomputable def nativePlanData44 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData43 nativePlanData40)

private noncomputable def nativePlanData45 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData44 nativePlanData39)

private noncomputable def nativePlanData46 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData45 nativePlanData38)

private noncomputable def nativePlanData47 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def nativePlanData48 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData49 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData50 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData49 nativePlanData48)

private noncomputable def nativePlanData51 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData50 nativePlanData47)

private noncomputable def nativePlanData52 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData51 nativePlanData46)

private noncomputable def nativePlanData53 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData52 nativePlanData37)

private noncomputable def nativePlanData54 : FormalRV.QParamPPM.QParamPPMAST := (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.add (.var "i") (.lit 1)) (.lit 0) (.add (.var "i") (.lit 2)) (.lit 2) (.add (.var "i") (.lit 3)))

private noncomputable def nativePlanData55 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 9), kind := .z, reg := .anc }] { idx := (.lit 1), reg := .c })

private noncomputable def nativePlanData56 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData55 nativePlanData54)

private noncomputable def nativePlanData57 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.lit 7))

private noncomputable def nativePlanData58 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData57 nativePlanData56)

private noncomputable def nativePlanData59 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.var "n") nativePlanData58)

private noncomputable def nativePlanData60 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def nativePlanData61 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData60 nativePlanData59)

private noncomputable def nativePlanData62 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData63 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData62 nativePlanData61)

private noncomputable def nativePlanData64 : Resources := { syndrome := (.lit 24), physical := (.lit 31), logical := (.lit 0), records := (.lit 6) }

private noncomputable def nativePlanData65 : State := { resources := nativePlanData64, recordSlots := [nativePlanData2], recordExports := [nativePlanData4], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData66 : Plan := (.node { source := nativePlanData62, target := nativePlanData52, before := nativePlanData11, after := nativePlanData65, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData67 : Resources := { syndrome := (.lit 24), physical := (.lit 31), logical := (.lit 1), records := (.lit 6) }

private noncomputable def nativePlanData68 : State := { resources := nativePlanData67, recordSlots := [nativePlanData2], recordExports := [nativePlanData4], ports := [nativePlanData8], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData69 : Plan := (.node { source := nativePlanData60, target := nativePlanData36, before := nativePlanData65, after := nativePlanData68, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData70 : Resources := { syndrome := (.lit 24), physical := (.add (.var "i") (.lit 33)), logical := (.lit 3), records := (.add (.var "i") (.lit 9)) }

private noncomputable def nativePlanData71 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("c[1]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 1))

private noncomputable def nativePlanData72 : RecordExport := { source := (.lit 1), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 1 }

private noncomputable def nativePlanData73 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }

private noncomputable def nativePlanData74 : PortExport := (.prepared (.lit 9) (.lit 2) 1)

private noncomputable def nativePlanData75 : PortExport := (.prepared (.lit 8) (.lit 1) 1)

private noncomputable def nativePlanData76 : PortExport := (.prepared (.lit 7) (.lit 0) 1)

private noncomputable def nativePlanData77 : PortExport := (.uncertain (some (.lit 0)) "loop-carried overwrite requires previous-iteration state selection")

private noncomputable def nativePlanData78 : State := { resources := nativePlanData70, recordSlots := [nativePlanData71, nativePlanData2], recordExports := [nativePlanData72, nativePlanData73], ports := [nativePlanData74, nativePlanData75, nativePlanData76, nativePlanData77], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 2 }

private noncomputable def nativePlanData79 : State := { resources := nativePlanData10, recordSlots := [nativePlanData2], recordExports := [nativePlanData73], ports := [nativePlanData77], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData80 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.add (.var "i") (.lit 1)), ranc := { lo := (.lit 31), hi := (.add (.var "i") (.lit 33)) }, rbits := { lo := (.lit 8), hi := (.add (.var "i") (.lit 9)) }, rrounds := (.lit 3) }))

private noncomputable def nativePlanData81 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 1 }] })))

private noncomputable def nativePlanData82 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 1 }]) })))

private noncomputable def nativePlanData83 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 1 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData84 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData83 nativePlanData82)

private noncomputable def nativePlanData85 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData84 nativePlanData40)

private noncomputable def nativePlanData86 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData85 nativePlanData39)

private noncomputable def nativePlanData87 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData86 nativePlanData81)

private noncomputable def nativePlanData88 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData51 nativePlanData87)

private noncomputable def nativePlanData89 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData88 nativePlanData80)

private noncomputable def nativePlanData90 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))

private noncomputable def nativePlanData91 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) }))

private noncomputable def nativePlanData92 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData91 nativePlanData90)

private noncomputable def nativePlanData93 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData92 nativePlanData89)

private noncomputable def nativePlanData94 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 3), records := (.lit 0) }

private noncomputable def nativePlanData95 : State := { resources := nativePlanData94, recordSlots := [nativePlanData2], recordExports := [nativePlanData73], ports := [nativePlanData74, nativePlanData75, nativePlanData76, nativePlanData77], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData96 : Plan := (.node { source := nativePlanData57, target := nativePlanData92, before := nativePlanData79, after := nativePlanData95, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData97 : Resources := { syndrome := (.lit 24), physical := (.lit 31), logical := (.lit 3), records := (.lit 6) }

private noncomputable def nativePlanData98 : State := { resources := nativePlanData97, recordSlots := [nativePlanData71, nativePlanData2], recordExports := [nativePlanData72, nativePlanData73], ports := [nativePlanData74, nativePlanData75, nativePlanData76, nativePlanData77], binders := [("i", (.lit 0), (.var "n"))], wireOffset := (.lit 0), depth := 1, blockNext := 2 }

private noncomputable def nativePlanData99 : Plan := (.node { source := nativePlanData55, target := nativePlanData88, before := nativePlanData95, after := nativePlanData98, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData100 : Plan := (.node { source := nativePlanData54, target := nativePlanData80, before := nativePlanData98, after := nativePlanData78, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData101 : Plan := (.node { source := nativePlanData56, target := nativePlanData89, before := nativePlanData95, after := nativePlanData78, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData99, nativePlanData100])

private noncomputable def nativePlanData102 : Plan := (.node { source := nativePlanData58, target := nativePlanData93, before := nativePlanData79, after := nativePlanData78, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData96, nativePlanData101])

private noncomputable def nativePlanData103 : Plan := (.node { source := nativePlanData59, target := nativePlanData33, before := nativePlanData68, after := nativePlanData9, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 24), physical := (.add (.sub (.var "n") (.lit 1)) (.lit 33)), logical := (.lit 3), records := (.add (.sub (.var "n") (.lit 1)) (.lit 9)) }), callee := none } [nativePlanData102])

private noncomputable def nativePlanData104 : Plan := (.node { source := nativePlanData61, target := nativePlanData37, before := nativePlanData65, after := nativePlanData9, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData69, nativePlanData103])

private noncomputable def nativePlanData105 : Plan := (.node { source := nativePlanData63, target := nativePlanData53, before := nativePlanData11, after := nativePlanData9, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData66, nativePlanData104])

noncomputable def shared : List (Option String × Plan) := [(none, nativePlanData105)]

theorem same_data : shared = ordinary := by rfl

#verify_clean same_data

end MetadataShared

artifact_chunked_text_def actualInput from "compiler/test/fixtures/translation/ReservationLoop.qppm"

def inputText : String := (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 44, Char.ofNat 32, Char.ofNat 101, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 100, Char.ofNat 61, Char.ofNat 51, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 113, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 50, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 113, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 124, Char.ofNat 84, Char.ofNat 62, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 111, Char.ofNat 114, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 60, Char.ofNat 61, Char.ofNat 32, Char.ofNat 105, Char.ofNat 32, Char.ofNat 60, Char.ofNat 32, Char.ofNat 110, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 124, Char.ofNat 67, Char.ofNat 67, Char.ofNat 90, Char.ofNat 62, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 55, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 57, Char.ofNat 93, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 112, Char.ofNat 109, Char.ofNat 114, Char.ofNat 111, Char.ofNat 116, Char.ofNat 40, Char.ofNat 112, Char.ofNat 105, Char.ofNat 47, Char.ofNat 50, Char.ofNat 94, Char.ofNat 101, Char.ofNat 41, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 113, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 104, Char.ofNat 32, Char.ofNat 105, Char.ofNat 43, Char.ofNat 49, Char.ofNat 32, Char.ofNat 109, Char.ofNat 97, Char.ofNat 103, Char.ofNat 105, Char.ofNat 99, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 97, Char.ofNat 116, Char.ofNat 101, Char.ofNat 115, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 44, Char.ofNat 105, Char.ofNat 43, Char.ofNat 50, Char.ofNat 41, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 50, Char.ofNat 44, Char.ofNat 105, Char.ofNat 43, Char.ofNat 51, Char.ofNat 41, Char.ofNat 10])

theorem input_fresh : actualInput = inputText := by rfl

#verify_clean input_fresh

artifact_proof_text_def proofInput from "compiler/test/fixtures/translation/ReservationLoop.qppm"

theorem proof_input_fresh : proofInput = actualInput := by
  simp only [proofInput, actualInput, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean proof_input_fresh

artifact_source_lines_def inputLines := "params n, e\ncode surface d=3\nprogram[q: 1, c: 2]:\n  measure Z q[0] -> c[0]\n  prepare |T> -> ancilla[0]\n  for 0 <= i < n:\n    prepare |CCZ> -> ancilla[7]\n    measure Z ancilla[9] -> c[1]\n    ppmrot(pi/2^e) Z q[0] with i+1 magic states anc[0,i+2) c[2,i+3)\n"

theorem input_lines_checked : FormalRV.Compile.ArtifactRead.executableLines false
    (FormalRV.Compile.ArtifactRead.lines inputText) = inputLines := by
  unfold inputText FormalRV.Compile.ArtifactRead.lines
    FormalRV.Compile.ArtifactSurface.significantChars
  simp only [String.toList_ofList, String.toList_append,
    FormalRV.Compile.ArtifactSurface.splitLines_eq_splitOn]
  apply (beq_iff_eq).mp
  decide +kernel

#verify_clean input_lines_checked

noncomputable def inputSource : FormalRV.QParamQEC.Syntax.SourceFile := FormalRV.Examples.ResourceComposition.Loop.source

theorem input_source_checked : FormalRV.Compile.ArtifactRead.source inputText =
    some inputSource := by
  unfold FormalRV.Compile.ArtifactRead.source
  rw [input_lines_checked]
  apply FormalRV.Compile.SourceFileEquality.source_eq_of_beq
  decide +kernel

#verify_clean input_source_checked

namespace FileData

private noncomputable def sourceBody0 : FormalRV.QParamPPM.QParamPPMAST := (.ppmRot false [{ qubit := (.lit 0), kind := .z, reg := .q }] (.var "e") (.add (.var "i") (.lit 1)) (.lit 0) (.add (.var "i") (.lit 2)) (.lit 2) (.add (.var "i") (.lit 3)))

private noncomputable def sourceBody1 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 9), kind := .z, reg := .anc }] { idx := (.lit 1), reg := .c })

private noncomputable def sourceBody2 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody1 sourceBody0)

private noncomputable def sourceBody3 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.lit 7))

private noncomputable def sourceBody4 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody3 sourceBody2)

private noncomputable def sourceBody5 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.var "n") sourceBody4)

private noncomputable def sourceBody6 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def sourceBody7 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody6 sourceBody5)

private noncomputable def sourceBody8 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def sourceBody9 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody8 sourceBody7)

private noncomputable def targetBody0 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.ppmRot { rneg := false, raxis := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }], rcommuting := true, rexp := (.var "e"), rmagic := (.add (.var "i") (.lit 1)), ranc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 31)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.add (.var "i") (.lit 33))) }, rbits := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 8)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.add (.var "i") (.lit 9))) }, rrounds := (.lit 3) }))

private noncomputable def targetBody1 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged1", yields := [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }] })))

private noncomputable def targetBody2 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 0)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }))))

private noncomputable def targetBody3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 0)), hi := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 24)) }))))

private noncomputable def targetBody4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged1", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 0)), hi := (.add (.add (.lit 24) (.mul (.var "i") (.lit 24))) (.lit 24)) }, eblocks := 1, eanc := (some { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 31)) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }]) })))

private noncomputable def targetBody5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 1 }] (some { mty := "merged1", mname := "LogicDataMerged1", manc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }, mcheckAnc := { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)) }, mout := { lo := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 0)), hi := (.add (.add (.lit 6) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 9)))) (.lit 6)) }, mcommuting := true })))

private noncomputable def targetBody6 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody5 targetBody4)

private noncomputable def targetBody7 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody6 targetBody3)

private noncomputable def targetBody8 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody7 targetBody2)

private noncomputable def targetBody9 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody8 targetBody1)

private noncomputable def targetBody10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 7)) }))

private noncomputable def targetBody11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }))

private noncomputable def targetBody12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 0)), hi := (.add (.add (.lit 31) (.mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))) (.lit 1)) }))

private noncomputable def targetBody13 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody12 targetBody11)

private noncomputable def targetBody14 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody13 targetBody10)

private noncomputable def targetBody15 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody14 targetBody9)

private noncomputable def targetBody16 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody15 targetBody0)

private noncomputable def targetBody17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 3)) })))

private noncomputable def targetBody18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 3))) (.lit 3)) }))

private noncomputable def targetBody19 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody18 targetBody17)

private noncomputable def targetBody20 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody19 targetBody16)

private noncomputable def targetBody21 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.var "n") targetBody20)

private noncomputable def targetBody22 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def targetBody23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetBody24 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody23 targetBody22)

private noncomputable def targetBody25 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody24 targetBody21)

private noncomputable def targetBody26 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def targetBody27 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def targetBody28 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 24) }))))

private noncomputable def targetBody29 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 24) }, eblocks := 1, eanc := (some { lo := (.lit 7), hi := (.lit 31) }), eparents := (some [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def targetBody30 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def targetBody31 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody30 targetBody29)

private noncomputable def targetBody32 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody31 targetBody28)

private noncomputable def targetBody33 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody32 targetBody27)

private noncomputable def targetBody34 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody33 targetBody26)

private noncomputable def targetBody35 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def targetBody36 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetBody37 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetBody38 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody37 targetBody36)

private noncomputable def targetBody39 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody38 targetBody35)

private noncomputable def targetBody40 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody39 targetBody34)

private noncomputable def targetBody41 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody40 targetBody25)

theorem source_same : ({ params := ["n", "e"], gadgets := [], progQubits := (some (.lit 1)), progBits := (some (.lit 2)), progBody := (some sourceBody9), codeDecl := (some ("surface", 3)), witnessDecl := none, codes := [] } : FormalRV.QParamQEC.Syntax.SourceFile) = inputSource := by rfl

#verify_clean source_same

theorem target_same : ({ params := ["n", "e"], witness := [], codes := [{ name := "Surface", n := 9, k := 1, d := 3, stabs := [(.uniform .x [1, 2]), (.uniform .x [0, 1, 3, 4]), (.uniform .x [4, 5, 7, 8]), (.uniform .x [6, 7]), (.uniform .z [0, 3]), (.uniform .z [1, 2, 4, 5]), (.uniform .z [3, 4, 6, 7]), (.uniform .z [5, 8])], logX := [(.uniform .x [0, 3, 6])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.add (.lit 1) (.mul (.var "n") (.lit 3))) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.add (.lit 2) (.add (.add (.lit 24) (.mul (.var "n") (.lit 24))) (.add (.lit 6) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 9))))))), progAnc := (some (.add (.lit 31) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 33))))), body := targetBody41, ftotals := { tBits := (.add (.add (.lit 24) (.mul (.var "n") (.lit 24))) (.add (.lit 6) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 9))))), tAnc := (.add (.lit 31) (.mul (.var "n") (.add (.sub (.var "n") (.lit 1)) (.lit 33)))), tQubits := (.lit 1) } } : FormalRV.QParamQEC.Syntax.File) = FormalRV.Examples.ResourceComposition.Loop.target := by rfl

#verify_clean target_same

end FileData

end FormalRV.Examples.CallSummaries.Compact.ReservationLoop

namespace FormalRV.Examples.CallSummaries.Compact.RecursiveLoop

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : State := { resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData2 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData3 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData4 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 2) nativePlanData3)

private noncomputable def nativePlanData5 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) nativePlanData4)

private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))

private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) nativePlanData6)

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData7 nativePlanData5)

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData13 nativePlanData12)

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData11)

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData10)

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData9)

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData20 nativePlanData19)

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData21 nativePlanData18)

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData22 nativePlanData17)

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData23 nativePlanData8)

private noncomputable def nativePlanData25 : FormalRV.QParamPPM.QParamPPMAST := (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i")))

private noncomputable def nativePlanData26 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.lit 2) nativePlanData25)

private noncomputable def nativePlanData27 : FormalRV.QParamPPM.QParamPPMAST := (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])

private noncomputable def nativePlanData28 : FormalRV.QParamPPM.QParamPPMAST := (.ite (.isZero (.var "d")) nativePlanData27 nativePlanData26)

private noncomputable def nativePlanData29 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData30 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData29 nativePlanData28)

private noncomputable def nativePlanData31 : State := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData32 : Plan := (.node { source := nativePlanData29, target := nativePlanData23, before := nativePlanData2, after := nativePlanData31, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData33 : Plan := (.node { source := nativePlanData27, target := nativePlanData6, before := nativePlanData31, after := nativePlanData31, serialBefore := 1, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData34 : State := { resources := { syndrome := (.lit 0), physical := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))), logical := (.lit 0), records := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := none, band := { lo := (.lit 0), hi := (.lit 0) }, depth := 1 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [("j", (.lit 0), (.lit 2))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData35 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [("j", (.lit 0), (.lit 2))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData37 : Callee := { name := "walk", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := .skip, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 0), physical := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)), logical := (.lit 0), records := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }, records := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := none, band := { lo := (.lit 0), hi := (.lit 0) }, depth := 0 }], ports := [], selfRank := (some "d"), recursion := (some { name := "walk", formals := ["d"], rank := "d", children := 2, actuals := [[(.sub (.var "d") (.lit 1))]], rows := [{ localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 3), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)) }, { localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 2), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }] }) }

private noncomputable def nativePlanData38 : Plan := (.node { source := nativePlanData25, target := nativePlanData36, before := nativePlanData35, after := nativePlanData34, serialBefore := 1, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData37) } [])

private noncomputable def nativePlanData39 : Plan := (.node { source := nativePlanData26, target := nativePlanData4, before := nativePlanData31, after := nativePlanData1, serialBefore := 1, serialAfter := 2, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))), logical := (.lit 0), records := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))) }), callee := none } [nativePlanData38])

private noncomputable def nativePlanData40 : Plan := (.node { source := nativePlanData28, target := nativePlanData8, before := nativePlanData31, after := nativePlanData1, serialBefore := 0, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData33, nativePlanData39])

private noncomputable def nativePlanData41 : Plan := (.node { source := nativePlanData30, target := nativePlanData24, before := nativePlanData2, after := nativePlanData1, serialBefore := 0, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData32, nativePlanData40])

private noncomputable def nativePlanData42 : State := { resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData43 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData44 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData45 : FormalRV.QParamPPM.QParamPPMAST := (.call "walk" [(.var "n")] (.gen (.var "#i")))

private noncomputable def nativePlanData46 : Callee := { name := "walk", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")]))))), losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, records := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], selfRank := none, recursion := (some { name := "walk", formals := ["d"], rank := "d", children := 2, actuals := [[(.sub (.var "d") (.lit 1))]], rows := [{ localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 3), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)) }, { localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 2), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }] }) }

private noncomputable def nativePlanData47 : Plan := (.node { source := nativePlanData45, target := nativePlanData44, before := nativePlanData43, after := nativePlanData42, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData46) } [])

def ordinary : List (Option String × Plan) := [((some "walk"), (.node { source := (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.ite (.isZero (.var "d")) (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }]) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i")))))), target := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")]))))), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, serialBefore := 0, serialAfter := 2, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } [(.node { source := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }), target := (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, serialBefore := 0, serialAfter := 0, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } []), (.node { source := (.ite (.isZero (.var "d")) (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }]) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i"))))), target := (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])))), before := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, after := { resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, serialBefore := 0, serialAfter := 2, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } [(.node { source := (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }]), target := (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }])), before := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, after := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, serialBefore := 1, serialAfter := 1, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := none } []), (.node { source := (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i")))), target := (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])), before := { resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, after := { resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }, serialBefore := 1, serialAfter := 2, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := (some { syndrome := (.lit 0), physical := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))), logical := (.lit 0), records := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))) }), callee := none } [(.node { source := (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i"))), target := (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [("j", (.lit 0), (.lit 2))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }, after := { resources := { syndrome := (.lit 0), physical := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))), logical := (.lit 0), records := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := none, band := { lo := (.lit 0), hi := (.lit 0) }, depth := 1 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [("j", (.lit 0), (.lit 2))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }, serialBefore := 1, serialAfter := 2, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := (some { name := "walk", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := .skip, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 0), physical := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)), logical := (.lit 0), records := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }, records := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := none, band := { lo := (.lit 0), hi := (.lit 0) }, depth := 0 }], ports := [], selfRank := (some "d"), recursion := (some { name := "walk", formals := ["d"], rank := "d", children := 2, actuals := [[(.sub (.var "d") (.lit 1))]], rows := [{ localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 3), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)) }, { localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 2), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }] }) }) } [])])])])), (none, (.node { source := (.call "walk" [(.var "n")] (.gen (.var "#i"))), target := (.call "walk" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), before := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, after := { resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }, serialBefore := 0, serialAfter := 1, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, loopPitch := none, callee := (some { name := "walk", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")]))))), losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, records := [{ source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }, { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }], ports := [], selfRank := none, recursion := (some { name := "walk", formals := ["d"], rank := "d", children := 2, actuals := [[(.sub (.var "d") (.lit 1))]], rows := [{ localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 3), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)) }, { localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 2), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }] }) }) } []))]

noncomputable def shared : List (Option String × Plan) := [((some "walk"), nativePlanData41), (none, nativePlanData47)]

theorem same_data : shared = ordinary := by rfl

#verify_clean same_data

namespace MetadataShared

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : Resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }

private noncomputable def nativePlanData2 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("c[0]", (.bits .cRec { lo := (.lit 0), hi := (.lit 2) } 0))

private noncomputable def nativePlanData3 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }

private noncomputable def nativePlanData4 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }

private noncomputable def nativePlanData5 : State := { resources := nativePlanData1, recordSlots := [nativePlanData2], recordExports := [nativePlanData3, nativePlanData4], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData6 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }

private noncomputable def nativePlanData7 : State := { resources := nativePlanData6, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 2) nativePlanData8)

private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) nativePlanData9)

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) nativePlanData11)

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData12 nativePlanData10)

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData18 nativePlanData17)

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData19 nativePlanData16)

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData20 nativePlanData15)

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData21 nativePlanData14)

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData25 nativePlanData24)

private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData26 nativePlanData23)

private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData27 nativePlanData22)

private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData28 nativePlanData13)

private noncomputable def nativePlanData30 : FormalRV.QParamPPM.QParamPPMAST := (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i")))

private noncomputable def nativePlanData31 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.lit 2) nativePlanData30)

private noncomputable def nativePlanData32 : FormalRV.QParamPPM.QParamPPMAST := (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])

private noncomputable def nativePlanData33 : FormalRV.QParamPPM.QParamPPMAST := (.ite (.isZero (.var "d")) nativePlanData32 nativePlanData31)

private noncomputable def nativePlanData34 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData35 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData34 nativePlanData33)

private noncomputable def nativePlanData36 : Resources := { syndrome := (.lit 0), physical := (.lit 3), logical := (.lit 0), records := (.lit 2) }

private noncomputable def nativePlanData37 : State := { resources := nativePlanData36, recordSlots := [nativePlanData2], recordExports := [nativePlanData4], ports := [], binders := [], wireOffset := (.var "rv_database"), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData38 : Plan := (.node { source := nativePlanData34, target := nativePlanData28, before := nativePlanData7, after := nativePlanData37, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData39 : Plan := (.node { source := nativePlanData32, target := nativePlanData11, before := nativePlanData37, after := nativePlanData37, serialBefore := 1, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData40 : Resources := { syndrome := (.lit 0), physical := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))), logical := (.lit 0), records := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))) }

private noncomputable def nativePlanData41 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := none, band := { lo := (.lit 0), hi := (.lit 0) }, depth := 1 }

private noncomputable def nativePlanData42 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := (some "loop-carried overwrite requires previous-iteration state selection"), binder := none, band := { lo := (.lit 0), hi := (.lit 2) }, depth := 0 }

private noncomputable def nativePlanData43 : State := { resources := nativePlanData40, recordSlots := [nativePlanData2], recordExports := [nativePlanData41, nativePlanData42], ports := [], binders := [("j", (.lit 0), (.lit 2))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData44 : State := { resources := nativePlanData6, recordSlots := [nativePlanData2], recordExports := [nativePlanData42], ports := [], binders := [("j", (.lit 0), (.lit 2))], wireOffset := (.var "rv_database"), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData45 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData46 : Resources := { syndrome := (.lit 0), physical := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)), logical := (.lit 0), records := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }

private noncomputable def nativePlanData47 : FormalRV.QParamQEC.Syntax.Prog := .skip

private noncomputable def nativePlanData48 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := none, band := { lo := (.lit 0), hi := (.lit 0) }, depth := 0 }

private noncomputable def nativePlanData49 : Callee := { name := "walk", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData47, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData46, records := [nativePlanData48], ports := [], selfRank := (some "d"), recursion := (some { name := "walk", formals := ["d"], rank := "d", children := 2, actuals := [[(.sub (.var "d") (.lit 1))]], rows := [{ localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 3), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)) }, { localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 2), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }] }) }

private noncomputable def nativePlanData50 : Plan := (.node { source := nativePlanData30, target := nativePlanData45, before := nativePlanData44, after := nativePlanData43, serialBefore := 1, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData49) } [])

private noncomputable def nativePlanData51 : Plan := (.node { source := nativePlanData31, target := nativePlanData9, before := nativePlanData37, after := nativePlanData5, serialBefore := 1, serialAfter := 2, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 0), physical := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))), logical := (.lit 0), records := (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))) }), callee := none } [nativePlanData50])

private noncomputable def nativePlanData52 : Plan := (.node { source := nativePlanData33, target := nativePlanData13, before := nativePlanData37, after := nativePlanData5, serialBefore := 0, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData39, nativePlanData51])

private noncomputable def nativePlanData53 : Plan := (.node { source := nativePlanData35, target := nativePlanData29, before := nativePlanData7, after := nativePlanData5, serialBefore := 0, serialAfter := 2, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData38, nativePlanData52])

private noncomputable def nativePlanData54 : Resources := { syndrome := (.lit 0), physical := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), logical := (.lit 0), records := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }

private noncomputable def nativePlanData55 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := true, isOpaque := true, unsupportedEscape := (some "recursive call source record writes require a fixed-point record-binding analysis"), binder := (some ("j", (.lit 0), (.lit 2))), band := { lo := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), hi := (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) }, depth := 0 }

private noncomputable def nativePlanData56 : State := { resources := nativePlanData54, recordSlots := [], recordExports := [nativePlanData55, nativePlanData4], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData57 : State := { resources := nativePlanData6, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData58 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def nativePlanData59 : FormalRV.QParamPPM.QParamPPMAST := (.call "walk" [(.var "n")] (.gen (.var "#i")))

private noncomputable def nativePlanData60 : Callee := { name := "walk", formals := ["d", "rv_database", "rv_ancillabase", "rv_logicalancillabase", "rv_synbase", "rv_recbase", "LogicData", "LogicalAncilla"], body := nativePlanData29, losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }, widths := nativePlanData1, records := [nativePlanData3, nativePlanData4], ports := [], selfRank := none, recursion := (some { name := "walk", formals := ["d"], rank := "d", children := 2, actuals := [[(.sub (.var "d") (.lit 1))]], rows := [{ localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 3), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 3)) }, { localCost := (.lit 0), solved := (.lit 0) }, { localCost := (.lit 2), solved := (.mul (.sub (.pow (.lit 2) (.add (.var "d") (.lit 1))) (.lit 1)) (.lit 2)) }] }) }

private noncomputable def nativePlanData61 : Plan := (.node { source := nativePlanData59, target := nativePlanData58, before := nativePlanData57, after := nativePlanData56, serialBefore := 0, serialAfter := 1, losses := nativePlanData0, loopPitch := none, callee := (some nativePlanData60) } [])

noncomputable def shared : List (Option String × Plan) := [((some "walk"), nativePlanData53), (none, nativePlanData61)]

theorem same_data : shared = ordinary := by rfl

#verify_clean same_data

end MetadataShared

artifact_chunked_text_def actualInput from "compiler/test/fixtures/translation/RecursiveLoop.qppm"

def inputText : String := (String.ofList [Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 10, Char.ofNat 119, Char.ofNat 105, Char.ofNat 116, Char.ofNat 110, Char.ofNat 101, Char.ofNat 115, Char.ofNat 115, Char.ofNat 32, Char.ofNat 110, Char.ofNat 61, Char.ofNat 50, Char.ofNat 10, Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 102, Char.ofNat 97, Char.ofNat 99, Char.ofNat 101, Char.ofNat 32, Char.ofNat 100, Char.ofNat 61, Char.ofNat 49, Char.ofNat 10, Char.ofNat 10, Char.ofNat 103, Char.ofNat 97, Char.ofNat 100, Char.ofNat 103, Char.ofNat 101, Char.ofNat 116, Char.ofNat 32, Char.ofNat 119, Char.ofNat 97, Char.ofNat 108, Char.ofNat 107, Char.ofNat 40, Char.ofNat 100, Char.ofNat 41, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 105, Char.ofNat 102, Char.ofNat 32, Char.ofNat 100, Char.ofNat 32, Char.ofNat 61, Char.ofNat 32, Char.ofNat 48, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 100, Char.ofNat 97, Char.ofNat 116, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 101, Char.ofNat 108, Char.ofNat 115, Char.ofNat 101, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 111, Char.ofNat 114, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 60, Char.ofNat 61, Char.ofNat 32, Char.ofNat 106, Char.ofNat 32, Char.ofNat 60, Char.ofNat 32, Char.ofNat 50, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 119, Char.ofNat 97, Char.ofNat 108, Char.ofNat 107, Char.ofNat 40, Char.ofNat 100, Char.ofNat 45, Char.ofNat 49, Char.ofNat 41, Char.ofNat 10, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 113, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 119, Char.ofNat 97, Char.ofNat 108, Char.ofNat 107, Char.ofNat 40, Char.ofNat 110, Char.ofNat 41, Char.ofNat 10])

theorem input_fresh : actualInput = inputText := by rfl

#verify_clean input_fresh

artifact_proof_text_def proofInput from "compiler/test/fixtures/translation/RecursiveLoop.qppm"

theorem proof_input_fresh : proofInput = actualInput := by
  simp only [proofInput, actualInput, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean proof_input_fresh

artifact_source_lines_def inputLines := "params n\nwitness n=2\ncode surface d=1\n\ngadget walk(d):\n  measure Z data[0] -> c[0]\n  if d = 0:\n    frame Z data[0]\n  else:\n    for 0 <= j < 2:\n      walk(d-1)\n\nprogram[q: 1, c: 1]:\n  walk(n)\n"

theorem input_lines_checked : FormalRV.Compile.ArtifactRead.executableLines false
    (FormalRV.Compile.ArtifactRead.lines inputText) = inputLines := by
  unfold inputText FormalRV.Compile.ArtifactRead.lines
    FormalRV.Compile.ArtifactSurface.significantChars
  simp only [String.toList_ofList, String.toList_append,
    FormalRV.Compile.ArtifactSurface.splitLines_eq_splitOn]
  apply (beq_iff_eq).mp
  decide +kernel

#verify_clean input_lines_checked

noncomputable def inputSource : FormalRV.QParamQEC.Syntax.SourceFile := { params := ["n"], gadgets := [{ name := "walk", params := ["d"], body := (.app (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c }) (.ite (.isZero (.var "d")) (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }]) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i")))))) }], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some (.call "walk" [(.var "n")] (.gen (.var "#i")))), codeDecl := (some ("surface", 1)), witnessDecl := (some [("n", 2)]), codes := [] }

theorem input_source_checked : FormalRV.Compile.ArtifactRead.source inputText =
    some inputSource := by
  unfold FormalRV.Compile.ArtifactRead.source
  rw [input_lines_checked]
  apply FormalRV.Compile.SourceFileEquality.source_eq_of_beq
  decide +kernel

#verify_clean input_source_checked

namespace FileData

private noncomputable def sourceBody0 : FormalRV.QParamPPM.QParamPPMAST := (.call "walk" [(.sub (.var "d") (.lit 1))] (.gen (.var "#i")))

private noncomputable def sourceBody1 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.lit 2) sourceBody0)

private noncomputable def sourceBody2 : FormalRV.QParamPPM.QParamPPMAST := (.frameP [{ qubit := (.lit 0), kind := .z, reg := .q }])

private noncomputable def sourceBody3 : FormalRV.QParamPPM.QParamPPMAST := (.ite (.isZero (.var "d")) sourceBody2 sourceBody1)

private noncomputable def sourceBody4 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .q }] { idx := (.lit 0), reg := .c })

private noncomputable def sourceBody5 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody4 sourceBody3)

private noncomputable def sourceBody6 : FormalRV.QParamPPM.QParamPPMAST := (.call "walk" [(.var "n")] (.gen (.var "#i")))

private noncomputable def targetBody0 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetBody1 : FormalRV.QParamQEC.Syntax.Prog := (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")])

private noncomputable def targetBody2 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 2) targetBody1)

private noncomputable def targetBody3 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) targetBody2)

private noncomputable def targetBody4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))

private noncomputable def targetBody5 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) targetBody4)

private noncomputable def targetBody6 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody5 targetBody3)

private noncomputable def targetBody7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] })))

private noncomputable def targetBody8 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))

private noncomputable def targetBody9 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))

private noncomputable def targetBody10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))

private noncomputable def targetBody11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true })))

private noncomputable def targetBody12 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody11 targetBody10)

private noncomputable def targetBody13 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody12 targetBody9)

private noncomputable def targetBody14 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody13 targetBody8)

private noncomputable def targetBody15 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody14 targetBody7)

private noncomputable def targetBody16 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))

private noncomputable def targetBody17 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetBody18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetBody19 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody18 targetBody17)

private noncomputable def targetBody20 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody19 targetBody16)

private noncomputable def targetBody21 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody20 targetBody15)

private noncomputable def targetBody22 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody21 targetBody6)

theorem source_same : ({ params := ["n"], gadgets := [{ name := "walk", params := ["d"], body := sourceBody5 }], progQubits := (some (.lit 1)), progBits := (some (.lit 1)), progBody := (some sourceBody6), codeDecl := (some ("surface", 1)), witnessDecl := (some [("n", 2)]), codes := [] } : FormalRV.QParamQEC.Syntax.SourceFile) = inputSource := by rfl

#verify_clean source_same

theorem target_same : ({ params := ["n"], witness := [("n", 2)], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "walk", gformals := [(.idx "d"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := targetBody22, gtotals := { tBits := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), tAnc := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.add (.lit 1) (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))))), progAnc := (some (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3)))))), body := targetBody0, ftotals := { tBits := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), tAnc := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), tQubits := (.lit 1) } } : FormalRV.QParamQEC.Syntax.File) = { params := ["n"], witness := [("n", 2)], codes := [{ name := "Surface", n := 1, k := 1, d := 1, stabs := [], logX := [(.uniform .x [0])], logZ := [(.uniform .z [0])] }], mergedDecls := [("merged1", "Surface", 1)], gadgets := [{ gname := "walk", gformals := [(.idx "d"), (.idx "rv_database"), (.idx "rv_ancillabase"), (.idx "rv_logicalancillabase"), (.idx "rv_synbase"), (.idx "rv_recbase"), (.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], gbody := (.seq (.seq (.seq (.seq (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) })) (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))) (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 3) }))) (.seq (.seq (.seq (.seq (.stmt (.mergeOp [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] (some { mty := "merged1", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 3) }, mout := { lo := (.lit 0), hi := (.lit 2) }, mcommuting := true }))) (.stmt (.extract (.lit 1) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 0) }, eblocks := 1, eanc := (some { lo := (.lit 3), hi := (.lit 3) }), eparents := (some [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]) })))) (.stmt (.decode (.lit 1) (some (.cSyn, { lo := (.lit 0), hi := (.lit 0) }))))) (.stmt (.decode (.lit 1) (some (.cRec, { lo := (.lit 0), hi := (.lit 2) }))))) (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }] }))))) (.seq (.forRange "rv_g0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d")))) (.stmt (.frame [{ lfam := "LogicData", patch := (.var "rv_database"), logical := (.lit 0), lkind := .z, boundDepth := 0 }]))) (.forRange "rv_e0" (.lit 0) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) (.var "d"))))) (.forRange "j" (.lit 0) (.lit 2) (.call "walk" [(.sub (.var "d") (.lit 1)), (.var "rv_database"), (.add (.add (.lit 3) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.lit 0) (.lit 0)), (.add (.add (.lit 2) (.mul (.var "j") (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))) (.lit 0)), (.var "LogicData"), (.var "LogicalAncilla")]))))), gtotals := { tBits := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), tAnc := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "d"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "d") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), tQubits := (.lit 1) } }], progFormals := [(.fam "Surface" (.lit 1) "LogicData"), (.fam "Surface" (.lit 0) "LogicalAncilla")], progQ := (some (.lit 1)), progC := (some (.add (.lit 1) (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))))), progAnc := (some (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3)))))), body := (.call "walk" [(.var "n"), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.lit 0), (.var "LogicData"), (.var "LogicalAncilla")]), ftotals := { tBits := (.add (.lit 2) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 2))))), tAnc := (.add (.lit 3) (.mul (.lit 2) (.mul (.sub (.lit 1) (.sub (.lit 1) (.var "n"))) (.mul (.sub (.pow (.lit 2) (.add (.sub (.var "n") (.lit 1)) (.lit 1))) (.lit 1)) (.lit 3))))), tQubits := (.lit 1) } } := by rfl

#verify_clean target_same

end FileData

end FormalRV.Examples.CallSummaries.Compact.RecursiveLoop

namespace FormalRV.Examples.CallSummaries.Compact.NestedPortBounds

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : State := { resources := { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 5), records := (.lit 6) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }], ports := [(.uncertain (some (.lit 4)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 3)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 2)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 1)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.prepared (.lit 0) (.lit 0) 0)], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData2 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def nativePlanData4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 6))) }))))

private noncomputable def nativePlanData5 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 54))) }))))

private noncomputable def nativePlanData6 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 54))) }, eblocks := 3, eanc := (some { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 61))) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def nativePlanData7 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 6))) }, mcommuting := true })))

private noncomputable def nativePlanData8 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData7 nativePlanData6)

private noncomputable def nativePlanData9 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData8 nativePlanData5)

private noncomputable def nativePlanData10 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData9 nativePlanData4)

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData10 nativePlanData3)

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))) }))

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }))

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }))

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData14 nativePlanData13)

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData12)

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData11)

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0))), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3))) })))

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0))), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3))) }))

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData19 nativePlanData18)

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData20 nativePlanData17)

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 1) nativePlanData21)

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 1)) }))

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 1)) }))

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData24 nativePlanData23)

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData25 nativePlanData22)

private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.lit 1) nativePlanData26)

private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData29 nativePlanData28)

private noncomputable def nativePlanData31 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData30 nativePlanData27)

private noncomputable def nativePlanData32 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .anc }, { qubit := (.lit 1), kind := .z, reg := .anc }, { qubit := (.lit 4), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData33 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.lit 2))

private noncomputable def nativePlanData34 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData33 nativePlanData32)

private noncomputable def nativePlanData35 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.lit 1) nativePlanData34)

private noncomputable def nativePlanData36 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .yState (.lit 1))

private noncomputable def nativePlanData37 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData36 nativePlanData35)

private noncomputable def nativePlanData38 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.lit 1) nativePlanData37)

private noncomputable def nativePlanData39 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def nativePlanData40 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData39 nativePlanData38)

private noncomputable def nativePlanData41 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [(.prepared (.lit 0) (.lit 0) 0)], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData42 : Plan := (.node { source := nativePlanData39, target := nativePlanData30, before := nativePlanData2, after := nativePlanData41, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData43 : State := { resources := { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 4), records := (.lit 6) }, recordSlots := [], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 1 }], ports := [(.uncertain (some (.lit 4)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 3)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.uncertain (some (.lit 2)) "escaping loop/branch preparation requires last-iteration or guarded state selection"), (.prepared (.lit 1) (.lit 0) 1), (.prepared (.lit 0) (.lit 0) 0)], binders := [("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData44 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [(.prepared (.lit 0) (.lit 0) 0)], binders := [("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

private noncomputable def nativePlanData45 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def nativePlanData46 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "j") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 6)) (.lit 6)) }))))

private noncomputable def nativePlanData47 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "j") (.lit 54)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 54)) (.lit 54)) }))))

private noncomputable def nativePlanData48 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "j") (.lit 54)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 54)) (.lit 54)) }, eblocks := 3, eanc := (some { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 7)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 61)) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def nativePlanData49 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 1)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "j") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 6)) (.lit 6)) }, mcommuting := true })))

private noncomputable def nativePlanData50 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData49 nativePlanData48)

private noncomputable def nativePlanData51 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData50 nativePlanData47)

private noncomputable def nativePlanData52 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData51 nativePlanData46)

private noncomputable def nativePlanData53 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData52 nativePlanData45)

private noncomputable def nativePlanData54 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 1)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 7)) }))

private noncomputable def nativePlanData55 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 1)) }))

private noncomputable def nativePlanData56 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 1)) }))

private noncomputable def nativePlanData57 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData56 nativePlanData55)

private noncomputable def nativePlanData58 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData57 nativePlanData54)

private noncomputable def nativePlanData59 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData58 nativePlanData53)

private noncomputable def nativePlanData60 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3)) })))

private noncomputable def nativePlanData61 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3)) }))

private noncomputable def nativePlanData62 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData61 nativePlanData60)

private noncomputable def nativePlanData63 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData62 nativePlanData59)

private noncomputable def nativePlanData64 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 1) nativePlanData63)

private noncomputable def nativePlanData65 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData66 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData29 nativePlanData65)

private noncomputable def nativePlanData67 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData66 nativePlanData64)

private noncomputable def nativePlanData68 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [(.prepared (.lit 1) (.lit 0) 1), (.prepared (.lit 0) (.lit 0) 0)], binders := [("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

private noncomputable def nativePlanData69 : Plan := (.node { source := nativePlanData36, target := nativePlanData66, before := nativePlanData44, after := nativePlanData68, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData70 : State := { resources := { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 3), records := (.lit 6) }, recordSlots := [("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 2))], recordExports := [{ source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 2 }], ports := [(.prepared (.lit 4) (.lit 2) 2), (.prepared (.lit 3) (.lit 1) 2), (.prepared (.lit 2) (.lit 0) 2), (.prepared (.lit 1) (.lit 0) 1), (.prepared (.lit 0) (.lit 0) 0)], binders := [("j", (.lit 0), (.lit 1)), ("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 2, blockNext := 1 }

private noncomputable def nativePlanData71 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [(.prepared (.lit 1) (.lit 0) 1), (.prepared (.lit 0) (.lit 0) 0)], binders := [("j", (.lit 0), (.lit 1)), ("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 2, blockNext := 0 }

private noncomputable def nativePlanData72 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def nativePlanData73 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def nativePlanData74 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 54) }))))

private noncomputable def nativePlanData75 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 54) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.lit 61) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def nativePlanData76 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData77 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData76 nativePlanData75)

private noncomputable def nativePlanData78 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData77 nativePlanData74)

private noncomputable def nativePlanData79 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData78 nativePlanData73)

private noncomputable def nativePlanData80 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData79 nativePlanData72)

private noncomputable def nativePlanData81 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def nativePlanData82 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData83 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData84 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData83 nativePlanData82)

private noncomputable def nativePlanData85 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData84 nativePlanData81)

private noncomputable def nativePlanData86 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData85 nativePlanData80)

private noncomputable def nativePlanData87 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))

private noncomputable def nativePlanData88 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) }))

private noncomputable def nativePlanData89 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData88 nativePlanData87)

private noncomputable def nativePlanData90 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData89 nativePlanData86)

private noncomputable def nativePlanData91 : State := { resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 3), records := (.lit 0) }, recordSlots := [], recordExports := [], ports := [(.prepared (.lit 4) (.lit 2) 2), (.prepared (.lit 3) (.lit 1) 2), (.prepared (.lit 2) (.lit 0) 2), (.prepared (.lit 1) (.lit 0) 1), (.prepared (.lit 0) (.lit 0) 0)], binders := [("j", (.lit 0), (.lit 1)), ("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 2, blockNext := 0 }

private noncomputable def nativePlanData92 : Plan := (.node { source := nativePlanData33, target := nativePlanData89, before := nativePlanData71, after := nativePlanData91, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData93 : Plan := (.node { source := nativePlanData32, target := nativePlanData86, before := nativePlanData91, after := nativePlanData70, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData94 : Plan := (.node { source := nativePlanData34, target := nativePlanData90, before := nativePlanData71, after := nativePlanData70, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData92, nativePlanData93])

private noncomputable def nativePlanData95 : Plan := (.node { source := nativePlanData35, target := nativePlanData64, before := nativePlanData68, after := nativePlanData43, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 3), records := (.lit 6) }), callee := none } [nativePlanData94])

private noncomputable def nativePlanData96 : Plan := (.node { source := nativePlanData37, target := nativePlanData67, before := nativePlanData44, after := nativePlanData43, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData69, nativePlanData95])

private noncomputable def nativePlanData97 : Plan := (.node { source := nativePlanData38, target := nativePlanData27, before := nativePlanData41, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 4), records := (.lit 6) }), callee := none } [nativePlanData96])

private noncomputable def nativePlanData98 : Plan := (.node { source := nativePlanData40, target := nativePlanData31, before := nativePlanData2, after := nativePlanData1, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData42, nativePlanData97])

def ordinary : List (Option String × Plan) := FormalRV.Examples.EmittedExtraction.Nested.plans

noncomputable def shared : List (Option String × Plan) := [(none, nativePlanData98)]

theorem same_data : shared = ordinary := by rfl

#verify_clean same_data

namespace MetadataShared

private noncomputable def nativePlanData0 : Losses := { mixedAxis := 0, axisErased := 0, outcomeSlot := 0, condMerged := 0, condFlattened := 0, magicSiteErased := 0, ancUnprepared := 0, yPrepUnfreed := 0, prepStateErased := 0, rotDetail := 0, frameP := 0, frameC := 0 }

private noncomputable def nativePlanData1 : Resources := { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 5), records := (.lit 6) }

private noncomputable def nativePlanData2 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 0 }

private noncomputable def nativePlanData3 : PortExport := (.uncertain (some (.lit 4)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData4 : PortExport := (.uncertain (some (.lit 3)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData5 : PortExport := (.uncertain (some (.lit 2)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData6 : PortExport := (.uncertain (some (.lit 1)) "escaping loop/branch preparation requires last-iteration or guarded state selection")

private noncomputable def nativePlanData7 : PortExport := (.prepared (.lit 0) (.lit 0) 0)

private noncomputable def nativePlanData8 : State := { resources := nativePlanData1, recordSlots := [], recordExports := [nativePlanData2], ports := [nativePlanData3, nativePlanData4, nativePlanData5, nativePlanData6, nativePlanData7], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 1 }

private noncomputable def nativePlanData9 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 0), records := (.lit 0) }

private noncomputable def nativePlanData10 : State := { resources := nativePlanData9, recordSlots := [], recordExports := [], ports := [], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def nativePlanData12 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 6))) }))))

private noncomputable def nativePlanData13 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 54))) }))))

private noncomputable def nativePlanData14 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 54))) }, eblocks := 3, eanc := (some { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 61))) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def nativePlanData15 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 6))) }, mcommuting := true })))

private noncomputable def nativePlanData16 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData15 nativePlanData14)

private noncomputable def nativePlanData17 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData16 nativePlanData13)

private noncomputable def nativePlanData18 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData17 nativePlanData12)

private noncomputable def nativePlanData19 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData18 nativePlanData11)

private noncomputable def nativePlanData20 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))) }))

private noncomputable def nativePlanData21 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }))

private noncomputable def nativePlanData22 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }))

private noncomputable def nativePlanData23 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData22 nativePlanData21)

private noncomputable def nativePlanData24 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData23 nativePlanData20)

private noncomputable def nativePlanData25 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData24 nativePlanData19)

private noncomputable def nativePlanData26 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0))), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3))) })))

private noncomputable def nativePlanData27 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0))), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3))) }))

private noncomputable def nativePlanData28 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData27 nativePlanData26)

private noncomputable def nativePlanData29 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData28 nativePlanData25)

private noncomputable def nativePlanData30 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 1) nativePlanData29)

private noncomputable def nativePlanData31 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 1)) }))

private noncomputable def nativePlanData32 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 1)) }))

private noncomputable def nativePlanData33 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData32 nativePlanData31)

private noncomputable def nativePlanData34 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData33 nativePlanData30)

private noncomputable def nativePlanData35 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.lit 1) nativePlanData34)

private noncomputable def nativePlanData36 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def nativePlanData37 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData38 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData37 nativePlanData36)

private noncomputable def nativePlanData39 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData38 nativePlanData35)

private noncomputable def nativePlanData40 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .anc }, { qubit := (.lit 1), kind := .z, reg := .anc }, { qubit := (.lit 4), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c })

private noncomputable def nativePlanData41 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.lit 2))

private noncomputable def nativePlanData42 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData41 nativePlanData40)

private noncomputable def nativePlanData43 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.lit 1) nativePlanData42)

private noncomputable def nativePlanData44 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .yState (.lit 1))

private noncomputable def nativePlanData45 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData44 nativePlanData43)

private noncomputable def nativePlanData46 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.lit 1) nativePlanData45)

private noncomputable def nativePlanData47 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def nativePlanData48 : FormalRV.QParamPPM.QParamPPMAST := (.app nativePlanData47 nativePlanData46)

private noncomputable def nativePlanData49 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 1), records := (.lit 0) }

private noncomputable def nativePlanData50 : State := { resources := nativePlanData49, recordSlots := [], recordExports := [], ports := [nativePlanData7], binders := [], wireOffset := (.lit 0), depth := 0, blockNext := 0 }

private noncomputable def nativePlanData51 : Plan := (.node { source := nativePlanData47, target := nativePlanData38, before := nativePlanData10, after := nativePlanData50, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData52 : Resources := { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 4), records := (.lit 6) }

private noncomputable def nativePlanData53 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 1 }

private noncomputable def nativePlanData54 : PortExport := (.prepared (.lit 1) (.lit 0) 1)

private noncomputable def nativePlanData55 : State := { resources := nativePlanData52, recordSlots := [], recordExports := [nativePlanData53], ports := [nativePlanData3, nativePlanData4, nativePlanData5, nativePlanData54, nativePlanData7], binders := [("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 1 }

private noncomputable def nativePlanData56 : State := { resources := nativePlanData9, recordSlots := [], recordExports := [], ports := [nativePlanData7], binders := [("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

private noncomputable def nativePlanData57 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def nativePlanData58 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "j") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 6)) (.lit 6)) }))))

private noncomputable def nativePlanData59 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "j") (.lit 54)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 54)) (.lit 54)) }))))

private noncomputable def nativePlanData60 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "j") (.lit 54)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 54)) (.lit 54)) }, eblocks := 3, eanc := (some { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 7)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 61)) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def nativePlanData61 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2)), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 1)) }, mcheckAnc := { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 1)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 7)) }, mout := { lo := (.add (.mul (.var "j") (.lit 6)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 6)) (.lit 6)) }, mcommuting := true })))

private noncomputable def nativePlanData62 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData61 nativePlanData60)

private noncomputable def nativePlanData63 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData62 nativePlanData59)

private noncomputable def nativePlanData64 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData63 nativePlanData58)

private noncomputable def nativePlanData65 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData64 nativePlanData57)

private noncomputable def nativePlanData66 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 1)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 7)) }))

private noncomputable def nativePlanData67 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 1)) }))

private noncomputable def nativePlanData68 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "j") (.lit 61)) (.lit 0)), hi := (.add (.mul (.var "j") (.lit 61)) (.lit 1)) }))

private noncomputable def nativePlanData69 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData68 nativePlanData67)

private noncomputable def nativePlanData70 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData69 nativePlanData66)

private noncomputable def nativePlanData71 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData70 nativePlanData65)

private noncomputable def nativePlanData72 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3)) })))

private noncomputable def nativePlanData73 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3)) }))

private noncomputable def nativePlanData74 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData73 nativePlanData72)

private noncomputable def nativePlanData75 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData74 nativePlanData71)

private noncomputable def nativePlanData76 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 1) nativePlanData75)

private noncomputable def nativePlanData77 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData78 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData37 nativePlanData77)

private noncomputable def nativePlanData79 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData78 nativePlanData76)

private noncomputable def nativePlanData80 : State := { resources := nativePlanData49, recordSlots := [], recordExports := [], ports := [nativePlanData54, nativePlanData7], binders := [("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 1, blockNext := 0 }

private noncomputable def nativePlanData81 : Plan := (.node { source := nativePlanData44, target := nativePlanData78, before := nativePlanData56, after := nativePlanData80, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData82 : Resources := { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 3), records := (.lit 6) }

private noncomputable def nativePlanData83 : (String × FormalRV.QParamQEC.Syntax.CSel) := ("c[0]", (.bits .cRec { lo := (.lit 4), hi := (.lit 6) } 2))

private noncomputable def nativePlanData84 : RecordExport := { source := (.lit 0), register := .c, maybeWritten := false, isOpaque := false, unsupportedEscape := none, binder := none, band := { lo := (.lit 4), hi := (.lit 6) }, depth := 2 }

private noncomputable def nativePlanData85 : PortExport := (.prepared (.lit 4) (.lit 2) 2)

private noncomputable def nativePlanData86 : PortExport := (.prepared (.lit 3) (.lit 1) 2)

private noncomputable def nativePlanData87 : PortExport := (.prepared (.lit 2) (.lit 0) 2)

private noncomputable def nativePlanData88 : State := { resources := nativePlanData82, recordSlots := [nativePlanData83], recordExports := [nativePlanData84], ports := [nativePlanData85, nativePlanData86, nativePlanData87, nativePlanData54, nativePlanData7], binders := [("j", (.lit 0), (.lit 1)), ("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 2, blockNext := 1 }

private noncomputable def nativePlanData89 : State := { resources := nativePlanData9, recordSlots := [], recordExports := [], ports := [nativePlanData54, nativePlanData7], binders := [("j", (.lit 0), (.lit 1)), ("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 2, blockNext := 0 }

private noncomputable def nativePlanData90 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def nativePlanData91 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.lit 0), hi := (.lit 6) }))))

private noncomputable def nativePlanData92 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.lit 0), hi := (.lit 54) }))))

private noncomputable def nativePlanData93 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.lit 0), hi := (.lit 54) }, eblocks := 3, eanc := (some { lo := (.lit 7), hi := (.lit 61) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def nativePlanData94 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.lit 2), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.lit 0), hi := (.lit 1) }, mcheckAnc := { lo := (.lit 1), hi := (.lit 7) }, mout := { lo := (.lit 0), hi := (.lit 6) }, mcommuting := true })))

private noncomputable def nativePlanData95 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData94 nativePlanData93)

private noncomputable def nativePlanData96 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData95 nativePlanData92)

private noncomputable def nativePlanData97 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData96 nativePlanData91)

private noncomputable def nativePlanData98 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData97 nativePlanData90)

private noncomputable def nativePlanData99 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 1), hi := (.lit 7) }))

private noncomputable def nativePlanData100 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData101 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def nativePlanData102 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData101 nativePlanData100)

private noncomputable def nativePlanData103 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData102 nativePlanData99)

private noncomputable def nativePlanData104 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData103 nativePlanData98)

private noncomputable def nativePlanData105 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.lit 0), hi := (.lit 3) })))

private noncomputable def nativePlanData106 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 3) }))

private noncomputable def nativePlanData107 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData106 nativePlanData105)

private noncomputable def nativePlanData108 : FormalRV.QParamQEC.Syntax.Prog := (.seq nativePlanData107 nativePlanData104)

private noncomputable def nativePlanData109 : Resources := { syndrome := (.lit 0), physical := (.lit 0), logical := (.lit 3), records := (.lit 0) }

private noncomputable def nativePlanData110 : State := { resources := nativePlanData109, recordSlots := [], recordExports := [], ports := [nativePlanData85, nativePlanData86, nativePlanData87, nativePlanData54, nativePlanData7], binders := [("j", (.lit 0), (.lit 1)), ("i", (.lit 0), (.lit 1))], wireOffset := (.lit 0), depth := 2, blockNext := 0 }

private noncomputable def nativePlanData111 : Plan := (.node { source := nativePlanData41, target := nativePlanData107, before := nativePlanData89, after := nativePlanData110, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData112 : Plan := (.node { source := nativePlanData40, target := nativePlanData104, before := nativePlanData110, after := nativePlanData88, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [])

private noncomputable def nativePlanData113 : Plan := (.node { source := nativePlanData42, target := nativePlanData108, before := nativePlanData89, after := nativePlanData88, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData111, nativePlanData112])

private noncomputable def nativePlanData114 : Plan := (.node { source := nativePlanData43, target := nativePlanData76, before := nativePlanData80, after := nativePlanData55, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 3), records := (.lit 6) }), callee := none } [nativePlanData113])

private noncomputable def nativePlanData115 : Plan := (.node { source := nativePlanData45, target := nativePlanData79, before := nativePlanData56, after := nativePlanData55, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData81, nativePlanData114])

private noncomputable def nativePlanData116 : Plan := (.node { source := nativePlanData46, target := nativePlanData35, before := nativePlanData50, after := nativePlanData8, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := (some { syndrome := (.lit 54), physical := (.lit 61), logical := (.lit 4), records := (.lit 6) }), callee := none } [nativePlanData115])

private noncomputable def nativePlanData117 : Plan := (.node { source := nativePlanData48, target := nativePlanData39, before := nativePlanData10, after := nativePlanData8, serialBefore := 0, serialAfter := 0, losses := nativePlanData0, loopPitch := none, callee := none } [nativePlanData51, nativePlanData116])

noncomputable def shared : List (Option String × Plan) := [(none, nativePlanData117)]

theorem same_data : shared = ordinary := by rfl

#verify_clean same_data

end MetadataShared

artifact_chunked_text_def actualInput from "compiler/test/fixtures/translation/NestedPortBounds.qppm"

def inputText : String := (String.ofList [Char.ofNat 99, Char.ofNat 111, Char.ofNat 100, Char.ofNat 101, Char.ofNat 32, Char.ofNat 115, Char.ofNat 116, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110, Char.ofNat 101, Char.ofNat 10, Char.ofNat 112, Char.ofNat 114, Char.ofNat 111, Char.ofNat 103, Char.ofNat 114, Char.ofNat 97, Char.ofNat 109, Char.ofNat 91, Char.ofNat 113, Char.ofNat 58, Char.ofNat 32, Char.ofNat 48, Char.ofNat 44, Char.ofNat 32, Char.ofNat 99, Char.ofNat 58, Char.ofNat 32, Char.ofNat 49, Char.ofNat 93, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 124, Char.ofNat 84, Char.ofNat 62, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 111, Char.ofNat 114, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 60, Char.ofNat 61, Char.ofNat 32, Char.ofNat 105, Char.ofNat 32, Char.ofNat 60, Char.ofNat 32, Char.ofNat 49, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 124, Char.ofNat 89, Char.ofNat 43, Char.ofNat 62, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 102, Char.ofNat 111, Char.ofNat 114, Char.ofNat 32, Char.ofNat 48, Char.ofNat 32, Char.ofNat 60, Char.ofNat 61, Char.ofNat 32, Char.ofNat 106, Char.ofNat 32, Char.ofNat 60, Char.ofNat 32, Char.ofNat 49, Char.ofNat 58, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 112, Char.ofNat 114, Char.ofNat 101, Char.ofNat 112, Char.ofNat 97, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 124, Char.ofNat 67, Char.ofNat 67, Char.ofNat 90, Char.ofNat 62, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 50, Char.ofNat 93, Char.ofNat 10, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 32, Char.ofNat 109, Char.ofNat 101, Char.ofNat 97, Char.ofNat 115, Char.ofNat 117, Char.ofNat 114, Char.ofNat 101, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 49, Char.ofNat 93, Char.ofNat 32, Char.ofNat 90, Char.ofNat 32, Char.ofNat 97, Char.ofNat 110, Char.ofNat 99, Char.ofNat 105, Char.ofNat 108, Char.ofNat 108, Char.ofNat 97, Char.ofNat 91, Char.ofNat 52, Char.ofNat 93, Char.ofNat 32, Char.ofNat 45, Char.ofNat 62, Char.ofNat 32, Char.ofNat 99, Char.ofNat 91, Char.ofNat 48, Char.ofNat 93, Char.ofNat 10])

theorem input_fresh : actualInput = inputText := by rfl

#verify_clean input_fresh

artifact_proof_text_def proofInput from "compiler/test/fixtures/translation/NestedPortBounds.qppm"

theorem proof_input_fresh : proofInput = actualInput := by
  simp only [proofInput, actualInput, List.append_eq, String.ofList_append]
  all_goals rfl

#verify_clean proof_input_fresh

artifact_source_lines_def inputLines := "code steane\nprogram[q: 0, c: 1]:\n  prepare |T> -> ancilla[0]\n  for 0 <= i < 1:\n    prepare |Y+> -> ancilla[1]\n    for 0 <= j < 1:\n      prepare |CCZ> -> ancilla[2]\n      measure Z ancilla[0] Z ancilla[1] Z ancilla[4] -> c[0]\n"

theorem input_lines_checked : FormalRV.Compile.ArtifactRead.executableLines false
    (FormalRV.Compile.ArtifactRead.lines inputText) = inputLines := by
  unfold inputText FormalRV.Compile.ArtifactRead.lines
    FormalRV.Compile.ArtifactSurface.significantChars
  simp only [String.toList_ofList, String.toList_append,
    FormalRV.Compile.ArtifactSurface.splitLines_eq_splitOn]
  apply (beq_iff_eq).mp
  decide +kernel

#verify_clean input_lines_checked

noncomputable def inputSource : FormalRV.QParamQEC.Syntax.SourceFile := FormalRV.Examples.EmittedExtraction.Nested.source

theorem input_source_checked : FormalRV.Compile.ArtifactRead.source inputText =
    some inputSource := by
  unfold FormalRV.Compile.ArtifactRead.source
  rw [input_lines_checked]
  apply FormalRV.Compile.SourceFileEquality.source_eq_of_beq
  decide +kernel

#verify_clean input_source_checked

namespace FileData

private noncomputable def sourceBody0 : FormalRV.QParamPPM.QParamPPMAST := (.measP [{ qubit := (.lit 0), kind := .z, reg := .anc }, { qubit := (.lit 1), kind := .z, reg := .anc }, { qubit := (.lit 4), kind := .z, reg := .anc }] { idx := (.lit 0), reg := .c })

private noncomputable def sourceBody1 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .cczState (.lit 2))

private noncomputable def sourceBody2 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody1 sourceBody0)

private noncomputable def sourceBody3 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "j" (.lit 0) (.lit 1) sourceBody2)

private noncomputable def sourceBody4 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .yState (.lit 1))

private noncomputable def sourceBody5 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody4 sourceBody3)

private noncomputable def sourceBody6 : FormalRV.QParamPPM.QParamPPMAST := (.forRange "i" (.lit 0) (.lit 1) sourceBody5)

private noncomputable def sourceBody7 : FormalRV.QParamPPM.QParamPPMAST := (.prepMagic .tState (.lit 0))

private noncomputable def sourceBody8 : FormalRV.QParamPPM.QParamPPMAST := (.app sourceBody7 sourceBody6)

private noncomputable def targetBody0 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.split (some { sblk := "LogicDataMerged0", yields := [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }] })))

private noncomputable def targetBody1 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cRec, { lo := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 6))) }))))

private noncomputable def targetBody2 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.decode (.lit 3) (some (.cSyn, { lo := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 54))) }))))

private noncomputable def targetBody3 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.extract (.lit 3) (some { eblk := { fam := "LogicDataMerged0", blk := (.lit 0), log := (.lit 0) }, edst := { lo := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 54)) (.add (.mul (.var "j") (.lit 54)) (.lit 54))) }, eblocks := 3, eanc := (some { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 61))) }), eparents := (some [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }]) })))

private noncomputable def targetBody4 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.mergeOp [{ lfam := "LogicalAncilla", patch := (.lit 0), logical := (.lit 0), lkind := .z, boundDepth := 0 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), logical := (.lit 0), lkind := .z, boundDepth := 1 }, { lfam := "LogicalAncilla", patch := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 2))), logical := (.lit 0), lkind := .z, boundDepth := 2 }] (some { mty := "merged3", mname := "LogicDataMerged0", manc := { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }, mcheckAnc := { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))) }, mout := { lo := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 6)) (.add (.mul (.var "j") (.lit 6)) (.lit 6))) }, mcommuting := true })))

private noncomputable def targetBody5 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody4 targetBody3)

private noncomputable def targetBody6 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody5 targetBody2)

private noncomputable def targetBody7 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody6 targetBody1)

private noncomputable def targetBody8 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody7 targetBody0)

private noncomputable def targetBody9 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 7))) }))

private noncomputable def targetBody10 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepPlus { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }))

private noncomputable def targetBody11 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .phys { lo := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 0))), hi := (.add (.mul (.var "i") (.lit 61)) (.add (.mul (.var "j") (.lit 61)) (.lit 1))) }))

private noncomputable def targetBody12 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody11 targetBody10)

private noncomputable def targetBody13 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody12 targetBody9)

private noncomputable def targetBody14 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody13 targetBody8)

private noncomputable def targetBody15 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .cczState (.lit 1) (some { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0))), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3))) })))

private noncomputable def targetBody16 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 0))), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.add (.add (.lit 1) (.mul (.var "j") (.lit 3))) (.lit 3))) }))

private noncomputable def targetBody17 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody16 targetBody15)

private noncomputable def targetBody18 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody17 targetBody14)

private noncomputable def targetBody19 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "j" (.lit 0) (.lit 1) targetBody18)

private noncomputable def targetBody20 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.prepState .yPlus { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 1)) }))

private noncomputable def targetBody21 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 0)), hi := (.add (.add (.lit 1) (.mul (.var "i") (.lit 4))) (.lit 1)) }))

private noncomputable def targetBody22 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody21 targetBody20)

private noncomputable def targetBody23 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody22 targetBody19)

private noncomputable def targetBody24 : FormalRV.QParamQEC.Syntax.Prog := (.forRange "i" (.lit 0) (.lit 1) targetBody23)

private noncomputable def targetBody25 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.magic .tState (.lit 1) (some { lo := (.lit 0), hi := (.lit 1) })))

private noncomputable def targetBody26 : FormalRV.QParamQEC.Syntax.Prog := (.stmt (.alloc .logical { lo := (.lit 0), hi := (.lit 1) }))

private noncomputable def targetBody27 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody26 targetBody25)

private noncomputable def targetBody28 : FormalRV.QParamQEC.Syntax.Prog := (.seq targetBody27 targetBody24)

theorem source_same : ({ params := [], gadgets := [], progQubits := (some (.lit 0)), progBits := (some (.lit 1)), progBody := (some sourceBody8), codeDecl := (some ("steane", 3)), witnessDecl := none, codes := [] } : FormalRV.QParamQEC.Syntax.SourceFile) = inputSource := by rfl

#verify_clean source_same

theorem target_same : ({ params := [], witness := [], codes := [{ name := "Steane", n := 7, k := 1, d := 3, stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]), (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])], logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }], mergedDecls := [("merged3", "Steane", 3)], gadgets := [], progFormals := [(.fam "Steane" (.lit 0) "LogicData"), (.fam "Steane" (.lit 5) "LogicalAncilla")], progQ := (some (.lit 0)), progC := (some (.lit 54)), progAnc := (some (.lit 61)), body := targetBody28, ftotals := { tBits := (.lit 54), tAnc := (.lit 61), tQubits := (.lit 0) } } : FormalRV.QParamQEC.Syntax.File) = FormalRV.Examples.EmittedExtraction.Nested.target := by rfl

#verify_clean target_same

end FileData

end FormalRV.Examples.CallSummaries.Compact.NestedPortBounds

