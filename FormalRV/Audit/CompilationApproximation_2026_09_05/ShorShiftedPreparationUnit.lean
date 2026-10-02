import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedConstant
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMasked
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPreparationUnitBounds

/-! Preparation certificates retain unit amplification at symbolic caller entries. -/

set_option autoImplicit false
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore

theorem ShorShiftedMasked.unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    (certificate value dim D R M cmap off site record hv hs).packet.bounds env =
      Bounds.exact := by
  exact ShorMaskedInstance.called_bounds_exact (ShorMaskedInstance.standard 23 cmap)
    (operands value) dim D R M off site record
    (by simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]) (hygiene value hv) hs env

theorem ShorShiftedFlagMasked.unit_bounds (value : GExpr) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    (certificate value dim D R M cmap off site record hv hs).packet.bounds env =
      Bounds.exact := by
  exact ShorMaskedInstance.called_bounds_exact (ShorMaskedInstance.standard 23 cmap)
    (operands value) dim D R M off site record
    (by simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]) (hygiene value hv) hs env

theorem ShorShiftedConstant.unit_bounds (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hs : "b" ∉ site.freeVars []) (env : VarEnv) :
    (certificate value dim D R M cmap off site record hv hs).packet.bounds env =
      Bounds.exact := by
  exact ShorConstantInstance.called_bounds_exact (ShorConstantInstance.standard 23 cmap)
    (operands value) dim D R M off site record
    (by simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]) (hygiene value hv) hs env

#verify_clean ShorShiftedMasked.unit_bounds
#verify_clean ShorShiftedFlagMasked.unit_bounds
#verify_clean ShorShiftedConstant.unit_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05
