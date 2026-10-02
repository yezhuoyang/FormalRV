import FormalRV.QParamSpecPPM.ResourceInputScope
import FormalRV.QParamSpecPPM.SSAReservation

/-! Arithmetic discharge for dense reservations in already scoped syntax. The tactic proves
the existing SSAReservation conditions; it does not change an address or assume uniqueness. -/

namespace FormalRV.QParamSpecPPM.ScopedSSAConditions

open Lean Elab Tactic FormalRV.Shor.Program.GateLang

elab "qppm_solve_scoped_ssa" : tactic => do
  evalTactic (← `(tactic| (
    qppm_reduce_resource_syntax
    simp only [SSAReservation.conditions, SSAReservation.destination]
    simp only [↓reduceIte, Option.some.injEq, reduceCtorEq, forall_eq_apply_imp_iff,
      forall_const, imp_false, not_false_eq_true, and_true, true_and, false_and, and_false,
      false_or, or_false]
    qppm_reduce_resource_syntax
    simp only [nexpr_eval]
    repeat' first | apply And.intro | intro
    all_goals try simp_all only [Option.some.injEq, reduceCtorEq]
    all_goals subst_vars
    all_goals try simp only [nexpr_eval]
    all_goals try simp only [List.find?_cons, Prod.fst, Prod.snd, String.reduceBEq, ↓reduceIte,
      Option.map_some, Option.getD_some] at *
    all_goals omega
  )))

end FormalRV.QParamSpecPPM.ScopedSSAConditions
