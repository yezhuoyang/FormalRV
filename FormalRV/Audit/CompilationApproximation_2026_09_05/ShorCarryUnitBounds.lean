import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarryLoops
import FormalRV.QParamSpecPPM.CitedUnitBounds

/-! Actual controlled carry calls preserve unit amplification in both execution orders. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore ScopedCalls
open ShorControlledCarry (Kind)

theorem bounds_exact (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (draft cap kind dim D R M off site record).bounds env = Bounds.exact := rfl

theorem descending_bounds_exact (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) (env : VarEnv) :
    (descending cap kind dim D R M off length site record hygiene).bounds env =
      Bounds.exact := by
  change Bounds.down _ _ = _
  exact Bounds.down_exact _ _ (fun _ ↦ bounds_exact cap kind dim D R M _ _ _ _)

theorem ascending_bounds_exact (cap : Capacity) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) (env : VarEnv) :
    (ascending cap dim D R M off length site record hygiene).bounds env = Bounds.exact := by
  rw [ascending, CitedLoopDraft.assembleChecked_bounds]
  apply Bounds.loop_exact
  intro k
  exact bounds_exact cap .maj dim D R M off (ascendingInside site)
    (ascendingRecord cap length site record) (("k", k) :: env)

#verify_clean bounds_exact
#verify_clean descending_bounds_exact
#verify_clean ascending_bounds_exact

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
