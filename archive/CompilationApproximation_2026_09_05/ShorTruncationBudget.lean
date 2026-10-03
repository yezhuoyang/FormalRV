import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorClauseTransfer
import FormalRV.QParamSpecPPM.TruncationBudget

/-! The actual saved Shor rotation allowance is evaluated with an explicitly supplied
truncation-error array. This connects each printed rung entry to the existing local Rz error;
composition through the full program must still account for channel amplification. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorTruncationBudget

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpecPPM

noncomputable def rungContext (ctx : Ctx) (i s : Nat) : Ctx :=
  ((TruncationBudget.supply ctx TruncationBudget.values).withVar "rv_i" (i : ℂ)).withVar
    "rv_s" (s : ℂ)

theorem rung_value (de : DefEnv) (fuel : Nat) (ctx : Ctx) (i s : Nat) (hs : s ≤ i) :
    SExpr.evalF de fuel (rungContext ctx i s) ShorClauseTransfer.rotationError =
      (RzTruncationPacket.error (i - s + 1) : ℂ) := by
  have hindex : (i : ℂ) - (s : ℂ) + (2 : ℂ) = ((i - s + 2 : Nat) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub hs]
    norm_num
  simp only [ShorClauseTransfer.rotationError, SExpr.evalF]
  change TruncationBudget.values (toN ((i : ℂ) - (s : ℂ) + (2 : ℂ))) = _
  rw [hindex]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  exact congrArg (fun x : ℝ ↦ (x : ℂ))
    (TruncationBudget.allowance_successor (i - s + 1))

theorem rung_inputs_supplied (ctx : Ctx) (i s : Nat) :
    ErrorInputs.Supplied (rungContext ctx i s) ShorClauseTransfer.rotationError := rfl

theorem rung_real_nonnegative (de : DefEnv) (fuel : Nat) (ctx : Ctx) (i s : Nat)
    (hs : s ≤ i) :
    (SExpr.evalF de fuel (rungContext ctx i s) ShorClauseTransfer.rotationError).im = 0 ∧
      0 ≤ (SExpr.evalF de fuel (rungContext ctx i s) ShorClauseTransfer.rotationError).re := by
  rw [rung_value de fuel ctx i s hs]
  exact ⟨rfl, (RzTruncationPacket.error_pos _).le⟩

#verify_clean rung_value
#verify_clean rung_inputs_supplied
#verify_clean rung_real_nonnegative

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorTruncationBudget
