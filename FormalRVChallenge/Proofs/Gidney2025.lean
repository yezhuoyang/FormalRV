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

theorem success_at_paper_point_with_faults :
    type_of% @Audit.Gidney2025.PaperPointMultiRun.success_at_paper_point_with_faults :=
  @Audit.Gidney2025.PaperPointMultiRun.success_at_paper_point_with_faults

end FormalRV.Headline.Gidney2025
