import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQftBuild

/-! The inverse QFT is checked against the printed library with retained swap calls. Its
truncated rotations keep their error; every exact coherent leaf uses unit amplification. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpec.QParamSpec
open ShorLocalCallees (context parameters)
open ShorPrintedReadout (printedContext printedRawGs printed_library)
open ScopedProductionCore (Bounds)
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] generated

theorem bounds_shape (dim D R M n base : Nat) :
    (generated dim D R M).draft.bounds (parameters n base) =
      Bounds.seq
        (Bounds.loop (fun i ↦ Bounds.seq
          (Bounds.loop (fun s ↦ ⟨RzTruncationPacket.error ((0 + i) - (0 + s)), 1, 1, 1⟩)
            ((0 + i) - 0)) Bounds.exact) (n - 0))
        (Bounds.loop (fun _ ↦ Bounds.exact) ((n / 2) - 0)) := by
  qppm_kernel_rfl

theorem full_bounds (dim D R M n base : Nat) :
    (generated dim D R M).draft.bounds (parameters n base) =
      ⟨ShorQftError.phaseError n, 1, 1, 1⟩ := by
  rw [bounds_shape]
  simp [Bounds.loop_unit, Bounds.seq, Bounds.exact, ShorQftError.phaseError]

theorem fits_budget (dim D R M n base : Nat) (de : DefEnv) (fuel : Nat) (ctx : Ctx) :
    ((generated dim D R M).draft.bounds (parameters n base)).error ≤
      (SExpr.evalF de fuel (ShorQftError.budgetContext ctx n)
        ShorClauseTransfer.synthesisBudget).re := by
  rw [full_bounds]
  exact ShorQftError.phase_fits_budget de fuel ctx n

#verify_clean bounds_shape
#verify_clean full_bounds
#verify_clean fits_budget

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft
