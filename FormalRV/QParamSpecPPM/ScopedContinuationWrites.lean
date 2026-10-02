import FormalRV.QParamSpecPPM.ClosedScopeContinuation
import FormalRV.QParamSpecPPM.SSAReservation

/-! Actual reserved write lists through a saved instruction continuation. Register names
and destinations are preserved; this is a structural list equation, not a count surrogate. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedContinuationWrites

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ClosedScopeSpine SSAReservation

theorem plug_writes (r : Register) (env : VarEnv) (ae : ArrEnv)
    (xs : List QParamPPMAST) (tail : QParamPPMAST) :
    writes r env ae (plug xs tail) = writes r env ae (plug xs .nop) ++ writes r env ae tail := by
  induction xs with
  | nil => simp [plug, writes, destination]
  | cons x xs ih =>
      simpa only [plug, List.foldr_cons, writes, List.append_assoc] using
        congrArg (fun ys ↦ writes r env ae x ++ ys) ih

#verify_clean plug_writes

end FormalRV.QParamSpecPPM.ScopedContinuationWrites
