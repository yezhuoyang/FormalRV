import FormalRV.Audit.Gidney2025.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointMultiRun

/-!
# Gidney 2025: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.Gidney2025`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.Gidney2025

theorem artifact_meets_printed_spec :
    type_of% @Audit.Gidney2025.Compilation.artifact_meets_printed_spec :=
  @Audit.Gidney2025.Compilation.artifact_meets_printed_spec

theorem paper_point_success_fault :
    type_of% @Audit.Gidney2025.PaperPointMultiRun.paper_point_success_fault :=
  @Audit.Gidney2025.PaperPointMultiRun.paper_point_success_fault

end FormalRV.Headline.Gidney2025
