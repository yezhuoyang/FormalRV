import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem preparation_advance_eval (n : Nat) (site : GExpr) (env : VarEnv) :
    (Nat.iterate (fun x => ScopedCalls.addIndex x (.lit 1)) n site).eval env [] =
      site.eval env [] + n := by
  induction n generalizing site with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, ScopedCalls.addIndex_eval]
    simp only [nexpr_eval]
    omega
#verify_clean preparation_advance_eval
namespace ShorMaskedInstance

theorem scoped_next_syntax (op : Operands) (site : GExpr) :
    (scopedCell op site).2.1 =
      Nat.iterate (fun x => ScopedCalls.addIndex x (.lit 1)) 21 site := by
  qppm_kernel_rfl

theorem run_site_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).after.next.eval env [] = site.eval env [] + 21 := by
  change (scopedCell op site).2.1.eval env [] = _
  rw [scoped_next_syntax, preparation_advance_eval]

theorem run_record_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).records.base.eval env [] =
      record.eval env [] + 63 := by
  have h := branch_upper_eval cap op dim D R M off site record env
  change R + (run cap op dim D R M off site record).records.base.eval env [] =
    R + (record.eval env [] + 63) at h
  exact Nat.add_left_cancel h

theorem run_upper_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).hi env = R + record.eval env [] + 63 := by
  change R + record.eval env [] +
    3 * ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (cell op)) = _
  rw [preparation_count]

theorem run_lower_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).lo env = R + record.eval env [] := by
  qppm_kernel_rfl

#verify_clean scoped_next_syntax
#verify_clean run_site_eval
#verify_clean run_record_eval
#verify_clean run_upper_eval
#verify_clean run_lower_eval
end ShorMaskedInstance
namespace ShorConstantInstance

theorem scoped_next_syntax (op : Operands) (site : GExpr) :
    (scopedCell op site).2.1 =
      Nat.iterate (fun x => ScopedCalls.addIndex x (.lit 1)) 3 site := by
  qppm_kernel_rfl

theorem run_site_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).after.next.eval env [] = site.eval env [] + 3 := by
  change (scopedCell op site).2.1.eval env [] = _
  rw [scoped_next_syntax, preparation_advance_eval]

theorem run_record_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).records.base.eval env [] =
      record.eval env [] + 9 := by
  have h := branch_upper_eval cap op dim D R M off site record env
  change R + (run cap op dim D R M off site record).records.base.eval env [] =
    R + (record.eval env [] + 9) at h
  exact Nat.add_left_cancel h

theorem run_upper_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).hi env = R + record.eval env [] + 9 := by
  change R + record.eval env [] +
    3 * ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (cell op)) = _
  rw [preparation_count]

theorem run_lower_eval (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (run cap op dim D R M off site record).lo env = R + record.eval env [] := by
  qppm_kernel_rfl

#verify_clean scoped_next_syntax
#verify_clean run_site_eval
#verify_clean run_record_eval
#verify_clean run_upper_eval
#verify_clean run_lower_eval
end ShorConstantInstance
end FormalRV.Audit.CompilationApproximation_2026_09_05
