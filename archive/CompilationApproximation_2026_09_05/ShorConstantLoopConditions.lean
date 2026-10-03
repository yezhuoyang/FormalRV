import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] branch

theorem loop_conditions_iff (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hy : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) (env : VarEnv) :
    (loop cap op dim D R M off site record hy).conditions env ↔
      D ≤ R + record.eval env [] ∧
      R + record.eval env [] + 9 * op.bits.eval env [] ≤ M ∧ M < dim ∧
      ∀ k < op.bits.eval env [],
        let inner := ("b", k) :: env
        let c := branch cap op dim D R M off (inside site) (recordInside cap op site record)
        off.eval inner [] = off.eval env [] ∧
        c.lo inner = R + record.eval env [] + 9 * k ∧
        c.hi inner = R + record.eval env [] + 9 * (k + 1) ∧ c.conditions inner := by
  simp only [loop, CitedLoopDraft.assembleChecked, CitedCallDraft.forRange,
    layout_pitch_eval, context, nexpr_eval, Nat.sub_zero, Nat.zero_add]

#verify_clean loop_conditions_iff
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
