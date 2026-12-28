import FormalRV.Audit.Zhou2025.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Zhou2025.Resource.Logical.ToffoliCount

/-!
# Zhou et al. 2025: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.Zhou2025`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.Zhou2025

theorem artifact_meets_row :
    type_of% @Audit.Zhou2025.Compilation.artifact_meets_row :=
  @Audit.Zhou2025.Compilation.artifact_meets_row

theorem success_at_point :
    type_of% @Audit.Zhou2025.Compilation.success_at_point :=
  @Audit.Zhou2025.Compilation.success_at_point

theorem zhou_toffoli_at_table_two :
    type_of% @Audit.Zhou2025.ResourceCount.zhou_toffoli_at_table_two :=
  @Audit.Zhou2025.ResourceCount.zhou_toffoli_at_table_two

end FormalRV.Headline.Zhou2025
