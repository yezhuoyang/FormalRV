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

theorem Shor_correct_verified_no_modmult_axioms :
    type_of% @Arithmetic.Shor_correct_verified_no_modmult_axioms :=
  @Arithmetic.Shor_correct_verified_no_modmult_axioms

theorem recoverable_mass_ge :
    type_of% @Shor.EkeraHastad.Normalization.recoverable_mass_ge :=
  @Shor.EkeraHastad.Normalization.recoverable_mass_ge

theorem dlog_good_prob :
    type_of% @Shor.DiscreteLog.dlog_good_prob :=
  @Shor.DiscreteLog.dlog_good_prob

end FormalRV.Headline.Shor
