import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactMeetsPrintedSpec
import FormalRV.Audit.Textbook.Semantic.Compilation.IdealRun

/-!
# Textbook Shor: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.Textbook`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.Textbook

theorem artifact_meets_printed_spec :
    type_of% @Audit.Textbook.Compilation.artifact_meets_printed_spec :=
  @Audit.Textbook.Compilation.artifact_meets_printed_spec

theorem ideal_run_success :
    type_of% @Audit.Textbook.Compilation.ideal_run_success :=
  @Audit.Textbook.Compilation.ideal_run_success

end FormalRV.Headline.Textbook
