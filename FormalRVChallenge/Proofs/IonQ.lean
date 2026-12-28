import FormalRV.Audit.IonQ.Semantic.Compilation.MeanSuccess

/-!
# IonQ: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.IonQ`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.IonQ

theorem ionq_mean_success_runs :
    type_of% @Audit.IonQ.Compilation.ionq_mean_success_runs :=
  @Audit.IonQ.Compilation.ionq_mean_success_runs

theorem ionq_mean_success_at_point :
    type_of% @Audit.IonQ.Compilation.ionq_mean_success_at_point :=
  @Audit.IonQ.Compilation.ionq_mean_success_at_point

end FormalRV.Headline.IonQ
