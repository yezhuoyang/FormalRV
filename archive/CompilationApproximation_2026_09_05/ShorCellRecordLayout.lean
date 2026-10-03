import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ToCirc

theorem record_step_eq (dim D R M : Nat) :
    recordStep dim D R M = ShorCell.recordWidth dim D R M := by
  simp only [recordStep, recordPitch,
    FormalRV.QParam.ExprBounds.upperBound_of_not_free "j" (.var "m")
      (ShorCell.recordWidth dim D R M) (ShorCell.width_fresh "j" dim D R M (by decide)),
    Option.getD_some]

theorem record_scalar (dim D R M : Nat) (env : VarEnv) :
    (recordStep dim D R M).eval env [] =
      (5736 * (GExpr.var "bits").eval env [] + 927) * (GExpr.var "bits").eval env [] + 36 := by
  rw [record_step_eq]
  exact ShorCell.width_eval dim D R M env

theorem record_fresh (v : String) (dim D R M : Nat) (hv : v ≠ "bits") :
    v ∉ (recordStep dim D R M).freeVars [] := by
  rw [record_step_eq]
  exact ShorCell.width_fresh v dim D R M hv

theorem inside_record_fresh (v : String) (dim D R M : Nat) (record : GExpr)
    (hv : v ≠ "bits") (hj : v ≠ "j") (hr : v ∉ record.freeVars []) :
    v ∉ (insideRecord dim D R M record).freeVars [] := by
  simp [insideRecord, FormalRV.Symbolic.NExpr.freeVars, record_fresh v dim D R M hv, hj, hr]

#verify_clean record_step_eq
#verify_clean record_scalar
#verify_clean record_fresh
#verify_clean inside_record_fresh
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
