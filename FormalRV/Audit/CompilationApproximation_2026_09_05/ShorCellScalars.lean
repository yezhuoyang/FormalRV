import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellEntries

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] = site.eval env [] +
      (1912 * (GExpr.var "bits").eval env [] + 309) * (GExpr.var "bits").eval env [] + 12 := by
  simp only [finalScope, ShorCellControlCopy.scope_scalar, site2, ShorMCP.scope_eval,
    site1, ShorCellControlCopy.scope_scalar]
  ring

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr)
    (env : VarEnv) :
    (finalRecords dim D R M cmap off record).base.eval env [] = record.eval env [] +
      (5736 * (GExpr.var "bits").eval env [] + 927) * (GExpr.var "bits").eval env [] + 36 := by
  simp only [finalRecords, ShorCellControlCopy.record_scalar, records2, ShorMCP.record_eval,
    records1, ShorCellControlCopy.record_scalar]
  ring

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] :=
  ShorCellControlCopy.scope_fresh v (site2 site) (site2_fresh v site hv hs)

theorem record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap off record).base.freeVars [] :=
  ShorCellControlCopy.record_fresh v dim D R M _ off _
    (records2_fresh v dim D R M cmap off record hv hr)

#verify_clean scope_eval
#verify_clean record_eval
#verify_clean scope_free
#verify_clean record_free
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
