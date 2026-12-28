import FormalRV.Audit.CainXu2026.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.CainXu2026.Semantic.Compilation.StochasticSuccess

/-!
# Cain, Xu et al. 2026: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.CainXu2026`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.CainXu2026

theorem artifact_meets_printed_spec :
    type_of% @Audit.CainXu2026.Compilation.artifact_meets_printed_spec :=
  @Audit.CainXu2026.Compilation.artifact_meets_printed_spec

theorem success_probability_with_faults :
    type_of% @Audit.CainXu2026.Compilation.success_probability_with_faults :=
  @Audit.CainXu2026.Compilation.success_probability_with_faults

end FormalRV.Headline.CainXu2026
