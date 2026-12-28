import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.StochasticSuccess

/-!
# Gidney and Ekerå 2021: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.GidneyEkera2021`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.GidneyEkera2021

theorem artifact_meets_printed_spec :
    type_of% @Audit.GidneyEkera2021.Compilation.artifact_meets_printed_spec :=
  @Audit.GidneyEkera2021.Compilation.artifact_meets_printed_spec

theorem success_probability_with_faults :
    type_of% @Audit.GidneyEkera2021.Compilation.success_probability_with_faults :=
  @Audit.GidneyEkera2021.Compilation.success_probability_with_faults

end FormalRV.Headline.GidneyEkera2021
