import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareTailConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedCallFamily
import FormalRV.QParamSpecPPM.EmptyRunCounts

/-! Final complement-masked preparation at the reused carry stage exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def prepTailCapacity (cmap : ToCirc.CMap) : ShorMaskedFamily.Capacity where
  sf := 17
  tf := 129
  cmap := cmap
  runScope := by intro role site; cases role <;> qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def prepLast (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 20 132
      (inverse dim D R M).after (inverse dim D R M).records (.lit 0) prepSource prepTarget :=
  CitedCallDraft.atEntry
    (ShorMaskedFamily.called
      (prepTailCapacity (inverse dim D R M).records.cmap) .ctrl dim D R M
      complement (inverse dim D R M).after.next (inverse dim D R M).records.base
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem suffix_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : ctrl < D) (hc : control < D)
    (hxc : ctrl ≠ control)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 956 * bits + 42 ≤ R) (hrec : R + 2868 * bits + 126 ≤ M) (hfit : M < dim) :
    (prepLast dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, args, complement, GExpr.subst,
    ShorMaskedFamily.args, ShorMaskedFamily.cell, ShorMaskedFamily.wire,
    ScopedRunAllocation.empty_preparations]

#verify_clean prepTailCapacity
#verify_clean prepLast
#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompare
