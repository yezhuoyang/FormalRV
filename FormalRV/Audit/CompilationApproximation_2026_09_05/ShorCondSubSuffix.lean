import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubConditions

/-! Final complement-constant preparation at the reused carry stage exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

noncomputable def prepLast (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 20 130
      (middle dim D R M).after (middle dim D R M).records (.lit 0) prepSource prepTarget :=
  CitedCallDraft.call (ShorControlledPrep.source_lookup .masked)
    (ShorControlledPrep.target_lookup .masked)
    ((CitedCallFrontend.localDraft (context dim D R M) 19 129
      ⟨(middle dim D R M).after.next, []⟩ (middle dim D R M).records (.lit 0)
      (ScopedCallBoundary.sourceBody (ShorControlledPrep.gadget .masked) args)
      (ScopedCallBoundary.targetBody (ShorControlledPrep.targetGadget .masked)
        args (middle dim D R M).after.next)).get (by qppm_kernel_rfl))

theorem suffix_conditions (dim D R M bits base N flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 248 * bits ≤ R) (hrec : R + 744 * bits ≤ M) (hfit : M < dim) :
    (prepLast dim D R M).conditions (parameters bits base N flag control scratch) := by
  qppm_solve_closed [context, parameters, args, complement, GExpr.subst]

#verify_clean prepLast
#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSub
