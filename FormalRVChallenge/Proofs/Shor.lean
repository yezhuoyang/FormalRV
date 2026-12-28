import FormalRV.Shor.PostQFT.PostQFTCompletion
import FormalRV.Shor.VerifiedShor.VerifiedShorTheorem
import FormalRV.Shor.EkeraHastad.Normalization
import FormalRV.Shor.DiscreteLog.TwoRegister

/-!
# Shor mathematics: headline theorems, bound to their proofs

The names of `FormalRVChallenge.Statements.Shor`, each with the statement and the proof of the
library's theorem.
-/

namespace FormalRV.Headline.Shor

theorem Shor_correct_var : type_of% @SQIRPort.Shor_correct_var := @SQIRPort.Shor_correct_var

theorem Shor_correct_verified :
    type_of% @Arithmetic.Shor_correct_verified :=
  @Arithmetic.Shor_correct_verified

theorem recoverable_mass_ge :
    type_of% @Shor.EkeraHastad.Normalization.recoverable_mass_ge :=
  @Shor.EkeraHastad.Normalization.recoverable_mass_ge

theorem dlog_good_outcome_prob_ge :
    type_of% @Shor.DiscreteLog.dlog_good_outcome_prob_ge :=
  @Shor.DiscreteLog.dlog_good_outcome_prob_ge

end FormalRV.Headline.Shor
