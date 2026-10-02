import FormalRV.QParamSpecPPM.ScopedContinuationWrites

/-! The existing SSA conditions and widths compose over saved sequence continuations. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ReservationContinuation

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang ClosedScopeSpine SSAReservation

theorem width_plug (r : Register) (env : VarEnv) (ae : ArrEnv)
    (xs : List QParamPPMAST) (tail : QParamPPMAST) :
    (width r (plug xs tail)).eval env ae =
      (width r (plug xs .nop)).eval env ae + (width r tail).eval env ae := by
  induction xs with
  | nil => simp [plug, width, destination, nexpr_eval]
  | cons x xs ih =>
      simpa only [plug, List.foldr_cons, width, nexpr_eval, Nat.add_assoc] using
        congrArg (fun n ↦ (width r x).eval env ae + n) ih

theorem conditions_plug (r : Register) (env : VarEnv) (ae : ArrEnv)
    (xs : List QParamPPMAST) (tail : QParamPPMAST) (base : Nat) :
    conditions r env ae base (plug xs tail) ↔
      conditions r env ae base (plug xs .nop) ∧
      conditions r env ae (base + (width r (plug xs .nop)).eval env ae) tail := by
  induction xs generalizing base with
  | nil => simp [plug, conditions, destination, width, nexpr_eval]
  | cons x xs ih =>
      simpa only [plug, List.foldr_cons, conditions, width, nexpr_eval,
        Nat.add_assoc, and_assoc] using
        and_congr_right (fun (_ : conditions r env ae base x) ↦
          ih (base + (width r x).eval env ae))

#verify_clean width_plug
#verify_clean conditions_plug

end FormalRV.QParamSpecPPM.ReservationContinuation
