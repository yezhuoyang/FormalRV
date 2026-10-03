import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCallOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorShiftedMultiplierLayout (sitePitch recordStep site_scalar record_scalar site_fresh)
open ShorShiftedMultiplierLoop (finalScope finalRecords)

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] = site.eval env [] +
      (956 * (GExpr.var "bits").eval env [] + 63) * (GExpr.var "bits").eval env [] := by
  simp [finalScope, addIndex_eval, mulIndex_eval, site_scalar, nexpr_eval, Nat.mul_comm]

theorem record_eval (dim D R M : Nat) (cmap : CMap) (record : GExpr) (env : VarEnv) :
    (finalRecords dim D R M cmap record).base.eval env [] = record.eval env [] +
      (2868 * (GExpr.var "bits").eval env [] + 189) * (GExpr.var "bits").eval env [] := by
  simp only [finalRecords, nexpr_eval, Nat.sub_zero, record_scalar, Nat.mul_comm]

theorem record_map (dim D R M : Nat) (cmap : CMap) (record : GExpr) :
    (finalRecords dim D R M cmap record).cmap = cmap := rfl

theorem record_step_fresh (v : String) (dim D R M : Nat) (hv : v ≠ "bits") :
    v ∉ (recordStep dim D R M).freeVars [] := by
  have h : ((recordStep dim D R M).freeVars []).all (fun x => x == "bits") = true := by
    qppm_kernel_rfl
  intro member
  have he : v = "bits" := by simpa using (List.all_eq_true.mp h v member)
  exact hv he

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] := by
  have hp := site_fresh v hv
  have mul_free (a b : GExpr) (ha : v ∉ a.freeVars []) (hb : v ∉ b.freeVars []) :
      v ∉ (mulIndex a b).freeVars [] := by
    unfold mulIndex
    split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]
  have hm := mul_free (.sub (.var "bits") (.lit 0)) sitePitch
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hv]) hp
  unfold finalScope addIndex
  split <;> simp_all [FormalRV.Symbolic.NExpr.freeVars]

theorem record_free (v : String) (dim D R M : Nat) (cmap : CMap) (record : GExpr)
    (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap record).base.freeVars [] := by
  simp [finalRecords, FormalRV.Symbolic.NExpr.freeVars, hv, hr, record_step_fresh v dim D R M hv]

#verify_clean scope_eval
#verify_clean record_eval
#verify_clean record_map
#verify_clean record_step_fresh
#verify_clean scope_free
#verify_clean record_free
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierCall
