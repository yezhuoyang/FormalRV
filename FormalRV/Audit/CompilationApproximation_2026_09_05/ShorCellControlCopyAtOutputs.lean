import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAt

set_option autoImplicit false
set_option maxRecDepth 1000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record rawBase : GExpr) (env : VarEnv)
    (hj : (GExpr.var "j").eval env [] < (GExpr.var "m").eval env [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] +
      4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 3 ≤ R)
    (hrec : R + record.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (certificate dim D R M cmap off site record rawBase).packet.conditions env :=
  ShorCellControlCopy.physical_admission dim D R M cmap off site record env
    hj hdata hanc hrec hfit

theorem intervals (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record rawBase : GExpr) (env : VarEnv) :
    (certificate dim D R M cmap off site record rawBase).packet.lo env =
      R + record.eval env [] ∧
    (certificate dim D R M cmap off site record rawBase).packet.hi env =
      R + record.eval env [] + 9 :=
  ShorCellControlCopy.intervals dim D R M cmap off site record env

theorem width_fresh : (ShorCellControlCopy.scope (.lit 0)).records.freeVars [] = [] := by
  qppm_kernel_rfl

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record rawBase : GExpr) :
    (certificate dim D R M cmap off site record rawBase).packet.isExact = true := by
  qppm_kernel_rfl

#verify_clean physical_admission
#verify_clean intervals
#verify_clean width_fresh
#verify_clean isExact
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAt
