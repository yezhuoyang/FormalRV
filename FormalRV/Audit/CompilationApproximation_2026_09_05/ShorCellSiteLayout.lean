import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellScalars

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLayout
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc

def sitePitch : GExpr := loopPitch (ShorCell.finalScope (.lit 0)).next

def insideSite (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "j" (.lit 0)) sitePitch)

theorem footprint : loopFootprint "j" (.var "m") (ShorCell.finalScope (.lit 0)).next =
    some sitePitch :=
  loopFootprint_of_not_free "j" (.var "m") (ShorCell.finalScope (.lit 0)).next
    (ShorCell.scope_free "j" (.lit 0) (by decide) (by decide))

theorem site_scalar (env : VarEnv) : sitePitch.eval env [] =
    (1912 * (GExpr.var "bits").eval env [] + 309) * (GExpr.var "bits").eval env [] + 12 := by
  rw [sitePitch, loopPitch_eval, ShorCell.scope_eval]
  simp [nexpr_eval]

theorem site_fresh (v : String) (hv : v ≠ "bits") : v ∉ sitePitch.freeVars [] := by
  unfold sitePitch loopPitch
  split
  · simp [FormalRV.Symbolic.NExpr.freeVars]
  · exact ShorCell.scope_free v (.lit 0) hv (by simp [FormalRV.Symbolic.NExpr.freeVars])

theorem inside_fresh (v : String) (site : GExpr) (hv : v ≠ "bits") (hj : v ≠ "j")
    (hs : v ∉ site.freeVars []) : v ∉ (insideSite site).freeVars [] := by
  have mul_free (a b : GExpr) (ha : v ∉ a.freeVars []) (hb : v ∉ b.freeVars []) :
      v ∉ (mulIndex a b).freeVars [] := by
    unfold mulIndex
    split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]
  have hm := mul_free (.var "j") sitePitch
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hj]) (site_fresh v hv)
  unfold insideSite loopOrdinal addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

#verify_clean footprint
#verify_clean site_scalar
#verify_clean site_fresh
#verify_clean inside_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLayout
