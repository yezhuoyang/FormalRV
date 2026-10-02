import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplierCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

structure Actuals where
  a : GExpr
  ainv : GExpr
  a_b_free : "b" ∉ a.freeVars []
  a_w_free : "w" ∉ a.freeVars []
  ainv_b_free : "b" ∉ ainv.freeVars []
  ainv_w_free : "w" ∉ ainv.freeVars []

def Actuals.inverse (a : Actuals) : GExpr := .mod (.sub (.var "N") a.ainv) (.var "N")

theorem Actuals.inverse_b_free (a : Actuals) : "b" ∉ a.inverse.freeVars [] := by
  simp [Actuals.inverse, FormalRV.Symbolic.NExpr.freeVars, a.ainv_b_free]

theorem Actuals.inverse_w_free (a : Actuals) : "w" ∉ a.inverse.freeVars [] := by
  simp [Actuals.inverse, FormalRV.Symbolic.NExpr.freeVars, a.ainv_w_free]

def tripActuals : Actuals where
  a := ShorStatements.tripConst "a"
  ainv := ShorStatements.tripConst "ainv"
  a_b_free := by simp [ShorStatements.tripConst, FormalRV.Symbolic.NExpr.freeVars]
  a_w_free := by simp [ShorStatements.tripConst, FormalRV.Symbolic.NExpr.freeVars]
  ainv_b_free := by simp [ShorStatements.tripConst, FormalRV.Symbolic.NExpr.freeVars]
  ainv_w_free := by simp [ShorStatements.tripConst, FormalRV.Symbolic.NExpr.freeVars]

def args (a : Actuals) : List GExpr :=
  [.var "bits", .var "N", a.a, a.ainv,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

#verify_clean Actuals.inverse_b_free
#verify_clean Actuals.inverse_w_free
#verify_clean tripActuals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
