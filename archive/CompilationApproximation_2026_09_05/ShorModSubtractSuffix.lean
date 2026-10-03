import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtractMiddleConditions

/-! Reuse the masked preparation family at the conditional adder's actual exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ToCirc
open ShorLocalCallees (context)

def prepTailCapacity (cmap : ToCirc.CMap) : ShorMaskedFamily.Capacity where
  sf := 19
  tf := 129
  cmap := cmap
  runScope := by intro role site; cases role <;> qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def prepLast (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 22 132
      (middle dim D R M).after (middle dim D R M).records (.lit 0) prepSource prepTarget :=
  CitedCallDraft.atEntry
    (ShorMaskedFamily.called (prepTailCapacity (middle dim D R M).records.cmap) .flag
      dim D R M complement (middle dim D R M).after.next (middle dim D R M).records.base
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem suffix_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : flag < D) (hc : control < D)
    (hxc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 708 * bits + 21 ≤ R) (hrec : R + 2124 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepLast dim D R M).conditions
      (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, prepArgs, complement, ShorMaskedFamily.args,
    ShorMaskedFamily.cell, ShorMaskedFamily.wire, GExpr.subst,
    ScopedRunAllocation.empty_preparations]

#verify_clean prepTailCapacity
#verify_clean prepLast
#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract
