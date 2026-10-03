import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceScalars
import FormalRV.QParamSpecPPM.ClosedProductionConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstance
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

theorem skip_conditions (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) (hf : 1 ≤ cap.sf)
    (hanc : D + site.eval env [] ≤ R)
    (hrec : R + record.eval env [] ≤ M) (hfit : M < dim) :
    (skip cap dim D R M off site record).conditions env := by
  qppm_prepare_closed [context, ScopedRunAllocation.empty_preparations]

theorem run_next_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).after.next.eval env [] =
      site.eval env [] + 21 := by
  have pin : (run cap op dim D R M off site record).after.next =
      ScopedRunAllocation.finalBase site (ScopedCheckedRun.merged (cell op)) := by
    rw [merged_cell]
    qppm_kernel_rfl
  rw [pin, ScopedRunAllocation.finalBase_eval, preparation_count]

theorem run_record_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).records.base.eval env [] =
      record.eval env [] + 63 := by
  have h := branch_upper_eval cap op dim D R M off site record env
  change R + (run cap op dim D R M off site record).records.base.eval env [] =
    R + (record.eval env [] + 63) at h
  exact Nat.add_left_cancel h

theorem branch_conditions (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) (hf : 1 ≤ cap.sf)
    (hc : off.eval env [] + op.control.eval env [] < D)
    (hm : off.eval env [] + op.mask.eval env [] < D)
    (ht : off.eval env [] + (targetWire op).eval env [] < D)
    (hcm : op.control.eval env [] ≠ op.mask.eval env [])
    (hct : op.control.eval env [] ≠ (targetWire op).eval env [])
    (hmt : op.mask.eval env [] ≠ (targetWire op).eval env [])
    (hanc : D + site.eval env [] + 21 ≤ R)
    (hrec : R + record.eval env [] + 63 ≤ M) (hfit : M < dim) :
    (branch cap op dim D R M off site record).conditions env := by
  refine ⟨run_conditions cap op dim D R M off site record env hf hc hm ht
    hcm hct hmt hanc hrec hfit, ?_, ?_⟩
  · apply skip_conditions cap dim D R M off
      (run cap op dim D R M off site record).after.next
      (run cap op dim D R M off site record).records.base env hf
    · rw [run_next_eval]
      omega
    · rw [run_record_eval]
      omega
    · exact hfit
  · change R + record.eval env [] +
        3 * ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (cell op)) =
        R + (run cap op dim D R M off site record).records.base.eval env []
    rw [preparation_count, run_record_eval]
    omega

#verify_clean skip_conditions
#verify_clean run_next_eval
#verify_clean run_record_eval
#verify_clean branch_conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstance
