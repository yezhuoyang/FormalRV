import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorTruncationBudget
import FormalRV.QParamSpecPPM.ControlledRzTruncation

/-! The controlled-phase drop bound fits the three synthesis allowances printed for a Shor
QFT rung. This is a local comparison, not a bound for intervening allocating channels. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftBudget

open FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec

theorem error_successor (k : Nat) :
    RzTruncationPacket.error k = 2 * RzTruncationPacket.error (k + 1) := by
  simp only [RzTruncationPacket.error, pow_succ]
  ring

theorem controlled_rung_allowance (de : DefEnv) (fuel : Nat) (ctx : Ctx) (i s : Nat)
    (hs : s ≤ i) :
    RzTruncationPacket.error (i - s) ≤
      3 * (SExpr.evalF de fuel (ShorTruncationBudget.rungContext ctx i s)
        ShorClauseTransfer.rotationError).re := by
  rw [ShorTruncationBudget.rung_value de fuel ctx i s hs, error_successor (i - s)]
  change 2 * RzTruncationPacket.error (i - s + 1) ≤
    3 * RzTruncationPacket.error (i - s + 1)
  linarith [RzTruncationPacket.error_pos (i - s + 1)]

theorem ladder_allowance (de : DefEnv) (fuel : Nat) (ctx : Ctx) (i : Nat) :
    ((List.range i).map (fun s ↦ RzTruncationPacket.error (i - s))).sum ≤
      ((List.range i).map (fun s ↦
        3 * (SExpr.evalF de fuel (ShorTruncationBudget.rungContext ctx i s)
          ShorClauseTransfer.rotationError).re)).sum := by
  apply List.sum_le_sum
  intro s hs
  exact controlled_rung_allowance de fuel ctx i s (List.mem_range.mp hs).le

#verify_clean error_successor
#verify_clean controlled_rung_allowance
#verify_clean ladder_allowance

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftBudget
