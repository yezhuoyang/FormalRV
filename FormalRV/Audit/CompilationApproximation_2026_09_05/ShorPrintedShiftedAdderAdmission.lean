import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCalledIntervals

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorPrintedShiftedForwardCarry (exitScope exitRecords recordStep record_step_eval)
attribute [local irreducible] ShorPrintedShiftedMajorityClosed.called
  ShorPrintedShiftedDescendingClosed.called

theorem next_eval (site : GExpr) (env : VarEnv) :
    (exitScope site).next.eval env [] =
      site.eval env [] + 103 * (GExpr.var "bits").eval env [] := by
  simp [exitScope, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    nexpr_eval, Nat.mul_comm]

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (env : VarEnv) :
    (exitRecords .maj dim D R M cmap off record).base.eval env [] =
      record.eval env [] + 309 * (GExpr.var "bits").eval env [] := by
  simp only [exitRecords, nexpr_eval, record_step_eval, Nat.sub_zero, Nat.mul_comm]

theorem record_free (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hr : "k" ∉ record.freeVars []) :
    "k" ∉ (exitRecords .maj dim D R M cmap off record).base.freeVars [] := by
  have hf : (recordStep .maj dim D R M cmap off record).freeVars [] = [] := by
    qppm_kernel_rfl
  simp [exitRecords, FormalRV.Symbolic.NExpr.freeVars, hr, hf]

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "k" ∉ off.freeVars []) (hs : "k" ∉ site.freeVars [])
    (hr : "k" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 206 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 618 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (called dim D R M cmap off site record hs).packet.conditions env := by
  have hf := ShorPrintedShiftedMajorityClosed.physical_admission dim D R M cmap
    off site record env ho hs hr hdata (by omega) (by omega) hfit
  have hl := ShorPrintedShiftedDescendingClosed.physical_admission .unmajority dim D R M cmap
    off (exitScope site).next (exitRecords .maj dim D R M cmap off record).base env
    ho (next_fresh site hs) (record_free dim D R M cmap off record hr) hdata
    (by rw [next_eval]; omega) (by rw [record_eval]; omega) hfit
  unfold called
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try first | qppm_kernel_rfl | decide
  change (first dim D R M cmap off site record hs).packet.conditions env ∧
    (second dim D R M cmap off site record hs).packet.conditions env ∧
    (first dim D R M cmap off site record hs).packet.hi env =
      (second dim D R M cmap off site record hs).packet.lo env
  refine ⟨hf, hl, ?_⟩
  change (ShorPrintedShiftedMajorityClosed.called
    dim D R M cmap off site record hs).packet.hi env = _
  rw [(ShorPrintedShiftedCalledIntervals.majority dim D R M cmap off site record hs env).2]
  unfold second
  rw [(ShorPrintedShiftedCalledIntervals.descending .unmajority dim D R M cmap off
    (exitScope site).next (exitRecords .maj dim D R M cmap off record).base
    (next_fresh site hs) env).1, record_eval]
  omega

#verify_clean next_eval
#verify_clean record_eval
#verify_clean record_free
#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedAdder
