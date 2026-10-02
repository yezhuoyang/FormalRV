import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPreparationExits
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarryScalars

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorControlledCarry (Kind)

theorem scoped_next_syntax (kind : Kind) (site : GExpr) :
    (scopedBody kind site).2.1 =
      Nat.iterate (fun x => ScopedCalls.addIndex x (.lit 1)) 103 site := by
  cases kind <;> qppm_kernel_rfl

#verify_clean scoped_next_syntax
theorem draft_site_eval (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (draft cap kind dim D R M off site record).after.next.eval env [] =
      site.eval env [] + 103 := by
  change (scopedBody kind site).2.1.eval env [] = _
  rw [scoped_next_syntax, preparation_advance_eval]

theorem draft_record_eval (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (draft cap kind dim D R M off site record).records.base.eval env [] =
      record.eval env [] + 309 := by
  cases kind <;> qppm_kernel_rfl

theorem draft_lower_eval (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (draft cap kind dim D R M off site record).lo env = R + record.eval env [] := by
  cases kind <;> qppm_kernel_rfl

theorem draft_upper_eval (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) :
    (draft cap kind dim D R M off site record).hi env = R + record.eval env [] + 309 := by
  cases kind <;> qppm_kernel_rfl

#verify_clean draft_site_eval
#verify_clean draft_record_eval
#verify_clean draft_lower_eval
#verify_clean draft_upper_eval
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

