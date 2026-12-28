import FormalRV.Audit.CainXuFixedSmallerCode.Semantic.Compilation.StochasticSuccess

/-!
# Cain, Xu et al. 2026, repaired program on the smaller code: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.CainXuFixedSmallerCode`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.CainXuFixedSmallerCode

theorem success_at_windows :
    type_of% @Audit.CainXuFixedSmallerCode.Compilation.success_at_windows :=
  @Audit.CainXuFixedSmallerCode.Compilation.success_at_windows

end FormalRV.Headline.CainXuFixedSmallerCode
