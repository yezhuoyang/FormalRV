import FormalRV.QParamSpecPPM.RzTruncationPacket
import FormalRV.QParamSpecPPM.ApproximateSpec

/-! An explicit synthesis-error array for the truncation policy. The compiler request exponent
is one greater than the source Rz exponent. Array index zero is defined too, but the compiler
connection below only uses successor indices. These are local error budgets, not an assertion
that an arbitrary enclosing program has additive error. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.TruncationBudget

open FormalRV.QParamSpec.QParamSpec

noncomputable def allowance (requestExponent : Nat) : ℝ :=
  RzTruncationPacket.error (requestExponent - 1)

noncomputable def values (requestExponent : Nat) : ℂ := allowance requestExponent

def supply (ctx : Ctx) (eps : Nat → ℂ) : Ctx :=
  { ctx with arrs := ("synthEps", eps) :: ctx.arrs }

theorem allowance_successor (k : Nat) :
    allowance (k + 1) = RzTruncationPacket.error k := by
  simp [allowance]

theorem allowance_positive (k : Nat) : 0 < allowance k :=
  RzTruncationPacket.error_pos _

theorem compiler_request_allowance (q k : FormalRV.Shor.Program.GateLang.GExpr)
    (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (ae : FormalRV.Shor.Program.GateLang.ArrEnv) :
    allowance ((FormalRV.QParamPPM.rzRotSym q k).exp.eval env ae) =
      RzTruncationPacket.error (k.eval env ae) := by
  exact allowance_successor _

theorem supplied_lookup (ctx : Ctx) (eps : Nat → ℂ) :
    (supply ctx eps).lookupArr "synthEps" = eps := rfl

theorem indexed_value (de : DefEnv) (fuel : Nat) (ctx : Ctx) (index : SExpr) (k : Nat)
    (hi : SExpr.evalF de fuel (supply ctx values) index = ((k + 1 : Nat) : ℂ)) :
    SExpr.evalF de fuel (supply ctx values) (.idx "synthEps" index) =
      (RzTruncationPacket.error k : ℂ) := by
  simp only [SExpr.evalF, hi, toN, toI_natCast, Int.toNat_natCast]
  rw [supplied_lookup]
  exact congrArg (fun x : ℝ ↦ (x : ℂ)) (allowance_successor k)

theorem indexed_nonzero (k : Nat) : values (k + 1) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt (allowance_positive _)

#verify_clean allowance_successor
#verify_clean allowance_positive
#verify_clean compiler_request_allowance
#verify_clean supplied_lookup
#verify_clean indexed_value
#verify_clean indexed_nonzero

end FormalRV.QParamSpecPPM.TruncationBudget
