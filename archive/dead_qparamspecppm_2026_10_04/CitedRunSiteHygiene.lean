import FormalRV.QParamSpecPPM.ScopedRunAllocation

/-! Primitive resource allocation introduces no new scalar variables in the site cursor.
Retained callers can propagate binder hygiene without expanding an emitted gate run. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

theorem ScopedPrimitiveSyntax.next_freeVars (base : GExpr) :
    (next base).freeVars [] = base.freeVars [] := by
  unfold next ScopedCalls.addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

theorem ScopedPrimitiveRotation.nextBase_freeVars (base : GExpr) (r : RotSym) :
    (nextBase base r).freeVars [] = base.freeVars [] := by
  unfold nextBase
  split
  · exact ScopedPrimitiveSyntax.next_freeVars base
  · split <;> simp only [ScopedPrimitiveSyntax.next_freeVars]
  · rfl

theorem ScopedRunAllocation.finalBase_freeVars (base : GExpr) (rs : List RotSym) :
    (finalBase base rs).freeVars [] = base.freeVars [] := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    rw [finalBase, ih, ScopedPrimitiveRotation.nextBase_freeVars]

#verify_clean ScopedPrimitiveSyntax.next_freeVars
#verify_clean ScopedPrimitiveRotation.nextBase_freeVars
#verify_clean ScopedRunAllocation.finalBase_freeVars

end FormalRV.QParamSpecPPM
