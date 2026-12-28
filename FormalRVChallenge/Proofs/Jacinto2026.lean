import FormalRV.Audit.Jacinto2026.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Jacinto2026.Resource.Logical.ToffoliCount

/-!
# Jacinto et al. 2026: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.Jacinto2026`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.Jacinto2026

theorem artifact_meets_printed_spec :
    type_of% @Audit.Jacinto2026.Compilation.artifact_meets_printed_spec :=
  @Audit.Jacinto2026.Compilation.artifact_meets_printed_spec

theorem success_at_point :
    type_of% @Audit.Jacinto2026.Compilation.success_at_point :=
  @Audit.Jacinto2026.Compilation.success_at_point

theorem jacinto_toffoli_monolithic :
    type_of% @Audit.Jacinto2026.ResourceCount.jacinto_toffoli_monolithic :=
  @Audit.Jacinto2026.ResourceCount.jacinto_toffoli_monolithic

end FormalRV.Headline.Jacinto2026
