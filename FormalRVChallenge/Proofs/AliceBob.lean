import FormalRV.Audit.AliceBob.Semantic.Compilation.CatEndToEnd
import FormalRV.Audit.AliceBob.Semantic.Validation.PointFault
import FormalRV.Audit.AliceBob.Resource.Logical.ToffoliCount

/-!
# Cat qubits (Alice & Bob): headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.AliceBob`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.AliceBob

theorem cat_artifact_meets_spec_e2e :
    type_of% @Audit.AliceBob.Compilation.cat_artifact_meets_spec_e2e :=
  @Audit.AliceBob.Compilation.cat_artifact_meets_spec_e2e

theorem success_at_point :
    type_of% @Audit.AliceBob.Semantic.Validation.success_at_point :=
  @Audit.AliceBob.Semantic.Validation.success_at_point

theorem alicebob_toffoli_at_paper_point :
    type_of% @Audit.AliceBob.ResourceCount.alicebob_toffoli_at_paper_point :=
  @Audit.AliceBob.ResourceCount.alicebob_toffoli_at_paper_point

end FormalRV.Headline.AliceBob
