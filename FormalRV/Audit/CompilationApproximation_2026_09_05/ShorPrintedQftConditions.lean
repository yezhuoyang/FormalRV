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

theorem conditions (dim D R M n base : Nat)
    (hdata : base + n ≤ D) (hanc : D + 3 * n + 9 * (n / 2) ≤ R)
    (hrec : R + 9 * n + 27 * (n / 2) ≤ M) (hfit : M < dim) :
    (generated dim D R M).draft.conditions (parameters n base) := by
  qppm_prepare_closed [printedContext, context, parameters]

#verify_clean conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft
