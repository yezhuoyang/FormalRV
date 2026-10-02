import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEntries

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] = site.eval env [] +
      (1912 * (GExpr.var "bits").eval env [] + 309) * (GExpr.var "bits").eval env [] + 6 := by
  simp only [finalScope, ShorMCPEncodeLoop.scope_eval, site4,
    ShorMCPControlCopy.scope_scalar, site3, ShorShiftedInPlace.scope_eval,
    site2, ShorMCPControlCopy.scope_scalar, site1, ShorMCPEncodeLoop.scope_eval]
  ring

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr)
    (env : VarEnv) :
    (finalRecords dim D R M cmap off record).base.eval env [] = record.eval env [] +
      (5736 * (GExpr.var "bits").eval env [] + 927) * (GExpr.var "bits").eval env [] + 18 := by
  simp only [finalRecords, ShorMCPEncodeLoop.record_eval, records4,
    ShorMCPControlCopy.record_scalar, records3, ShorShiftedInPlace.record_eval,
    records2, ShorMCPControlCopy.record_scalar, records1, ShorMCPEncodeLoop.record_eval]
  ring

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] :=
  ShorMCPEncodeLoop.scope_free v (site4 site) hv (site4_fresh v site hv hs)

theorem record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap) (off record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap off record).base.freeVars [] :=
  ShorMCPEncodeLoop.record_free v _ _ hv (records4_fresh v dim D R M cmap off record hv hr)

#verify_clean scope_eval
#verify_clean record_eval
#verify_clean scope_free
#verify_clean record_free
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
