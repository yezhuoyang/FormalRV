import FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRegression

/-! Admission must fail for actual target mutations that reuse a public outcome, read an
outcome written only conditionally, or reserve fewer VM handles than the compiler emits. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRejection

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open BackwardClassicalRegression (scopedTarget parameters capacity)

def unrenamed : QParamPPMAST :=
  ((Synthesis.resolve Synthesis.truncate BackwardClassicalRegression.rawTarget).bind fun p ↦
    (ClosedBranchScoping.inlineCallsScoped [] 128 p).map Prod.fst).getD .nop

theorem unrenamed_private_writes :
    SSAReservation.writes .m (parameters 1 0) [] unrenamed = [0, 1, 0, 1, 0, 1] := by
  qppm_kernel_rfl

theorem unrenamed_private_ssa_rejected :
    ¬ SSAReservation.Verified unrenamed (parameters 1 0) [] := by
  intro h
  have hn := (h.ssa .m).1
  rw [unrenamed_private_writes] at hn
  simp at hn

theorem emitted_private_writes :
    SSAReservation.writes .m (parameters 2 0) [] scopedTarget =
      [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5] := by
  qppm_kernel_rfl

def repeatPublic : QParamPPMAST → QParamPPMAST
  | .meas q _ => .meas q (.lit 0)
  | .app a b => .app (repeatPublic a) (repeatPublic b)
  | .forRangeDown v n b => .forRangeDown v n (repeatPublic b)
  | p => p

theorem repeated_public_write_rejected :
    ¬ SSAReservation.conditions .c (parameters 2 0) [] 0 (repeatPublic scopedTarget) := by
  qppm_reduce_resource_syntax
  simp [SSAReservation.conditions, SSAReservation.width, SSAReservation.destination,
    ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
    nexpr_eval, parameters]
  exact ⟨1, by decide, by decide⟩

def conditionalPublic : QParamPPMAST → QParamPPMAST
  | .meas q r => .cond ⟨.lit 0, .m⟩ (.meas q r)
  | .app a b => .app (conditionalPublic a) (conditionalPublic b)
  | .forRangeDown v n b => .forRangeDown v n (conditionalPublic b)
  | p => p

theorem skipped_public_write_rejected :
    ¬ AccessSummary.Verified (conditionalPublic scopedTarget) (parameters 1 0) [] := by
  unfold AccessSummary.Verified
  decide +kernel

theorem insufficient_public_capacity :
    ¬ AccessCapacity.Admitted scopedTarget (parameters 1 0) [] (fun _ ↦ 0) := by
  intro h
  have hc := h.2.2 .c
  have hw : (SSAReservation.width .c scopedTarget).eval (parameters 1 0) [] = 1 := by
    qppm_kernel_rfl
  rw [hw] at hc
  exact Nat.not_succ_le_zero 0 hc

#verify_clean repeated_public_write_rejected
#verify_clean unrenamed_private_writes
#verify_clean unrenamed_private_ssa_rejected
#verify_clean emitted_private_writes
#verify_clean skipped_public_write_rejected
#verify_clean insufficient_public_capacity

end FormalRV.Audit.CompilationApproximation_2026_09_05.BackwardClassicalRejection
