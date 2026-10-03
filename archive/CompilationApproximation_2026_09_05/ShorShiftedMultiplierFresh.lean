import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLayout

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLayout
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc

theorem record_b_free (dim D R M : Nat) :
    "b" ∉ (recordStep dim D R M).freeVars [] := by
  apply of_decide_eq_true
  qppm_kernel_rfl

theorem record_k_free (dim D R M : Nat) :
    "k" ∉ (recordStep dim D R M).freeVars [] := by
  apply of_decide_eq_true
  qppm_kernel_rfl

theorem record_w_free (dim D R M : Nat) :
    "w" ∉ (recordStep dim D R M).freeVars [] := by
  apply of_decide_eq_true
  qppm_kernel_rfl

theorem inside_site_fresh (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hw : v ≠ "w") (hs : v ∉ site.freeVars []) : v ∉ (insideSite site).freeVars [] := by
  have hp := site_fresh v hv
  have mul_free (a b : GExpr) (ha : v ∉ a.freeVars []) (hb : v ∉ b.freeVars []) :
      v ∉ (mulIndex a b).freeVars [] := by
    unfold mulIndex
    split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]
  have hm := mul_free (.var "w") sitePitch (by simp [FormalRV.Symbolic.NExpr.freeVars, hw]) hp
  change v ∉ (addIndex site (mulIndex (.var "w") sitePitch)).freeVars []
  unfold addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

theorem loop_hygiene (site : GExpr) (hs : "w" ∉ site.freeVars []) :
    loopLayoutOK "w" (.lit 0) site sitePitch = true := by
  have hp := site_fresh "w" (by decide)
  simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs, hp]

#verify_clean record_b_free
#verify_clean record_k_free
#verify_clean record_w_free
#verify_clean inside_site_fresh
#verify_clean loop_hygiene
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLayout
