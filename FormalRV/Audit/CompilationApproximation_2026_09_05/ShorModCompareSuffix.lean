import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareTailConditions

/-! Final complement-constant preparation at the reused carry stage exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

noncomputable def prepLast (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 22 133
      (inverse dim D R M).after (inverse dim D R M).records (.lit 0) prepSource prepTarget :=
  CitedCallDraft.atEntry
    (ShorConstantFamily.called
      (ShorConstantFamily.comparisonTail (inverse dim D R M).records.cmap)
      dim D R M complement (inverse dim D R M).after.next (inverse dim D R M).records.base
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)


theorem suffix_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 460 * bits + 21 ≤ R) (hrec : R + 1380 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepLast dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, args, complement, GExpr.subst,
    ShorConstantFamily.args, ShorConstantFamily.cell, ScopedRunAllocation.empty_preparations]

#verify_clean prepLast
#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompare
