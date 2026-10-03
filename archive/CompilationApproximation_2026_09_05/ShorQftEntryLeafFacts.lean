import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntrySwap
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.QParamSpecPPM.ScopedRunAccounting

/-! Physical admission and record intervals for the printed coherent QFT leaves. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

namespace ShorQftEntryParts

theorem h_admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) (env : VarEnv)
    (hdata : off.eval env [] + (GExpr.var "i").eval env [] < D)
    (hanc : D + s.next.eval env [] + 3 ≤ R)
    (hrec : R + a.base.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (hadamard dim D R M s a off).packet.conditions env := by
  change (ProductionDraft.run (printedContext dim D R M) 29 a off s.next hSource).conditions env
  qppm_prepare_closed [printedContext, ShorLocalCallees.context, hSource]
  all_goals omega

theorem h_intervals (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) (env : VarEnv) :
    (hadamard dim D R M s a off).packet.lo env = R + a.base.eval env [] ∧
      (hadamard dim D R M s a off).packet.hi env = R + a.base.eval env [] + 9 := by
  constructor <;> qppm_kernel_rfl

end ShorQftEntryParts
namespace ShorQftEntrySwap

theorem body_admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (env : VarEnv) (hi : (GExpr.var "i").eval env [] < (GExpr.var "m").eval env [] / 2)
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 9 ≤ R)
    (hrec : R + a.base.eval env [] + 27 ≤ M) (hfit : M < dim) :
    (body dim D R M s a off).packet.conditions env := by
  change (ProductionDraft.run (printedContext dim D R M) 29 a off s.next source).conditions env
  qppm_prepare_closed [printedContext, ShorLocalCallees.context, source, gadget, args,
    ScopedCallBoundary.sourceBody, GExpr.subst]
  all_goals omega

theorem admission (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr)
    (env : VarEnv) (hi : (GExpr.var "i").eval env [] < (GExpr.var "m").eval env [] / 2)
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + s.next.eval env [] + 9 ≤ R)
    (hrec : R + a.base.eval env [] + 27 ≤ M) (hfit : M < dim) :
    (called dim D R M s a off).packet.conditions env := by
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide,
    body_admission dim D R M ⟨s.next, []⟩ a off env hi hdata hanc hrec hfit⟩

theorem intervals (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) (env : VarEnv) :
    (called dim D R M s a off).packet.lo env = R + a.base.eval env [] ∧
      (called dim D R M s a off).packet.hi env = R + a.base.eval env [] + 27 := by
  constructor <;> qppm_kernel_rfl

end ShorQftEntrySwap
#verify_clean ShorQftEntryParts.h_admission
#verify_clean ShorQftEntryParts.h_intervals
#verify_clean ShorQftEntrySwap.body_admission
#verify_clean ShorQftEntrySwap.admission
#verify_clean ShorQftEntrySwap.intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05
