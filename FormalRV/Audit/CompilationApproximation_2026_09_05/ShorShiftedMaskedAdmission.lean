import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
import FormalRV.QParamSpecPPM.ClosedProductionConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedBranchAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedLoopConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorMaskedInstance
open ShorLocalCallees (context)

theorem physical_admission (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hv : "b" ∉ value.freeVars []) (ho : "b" ∉ off.freeVars [])
    (hs : "b" ∉ site.freeVars []) (hr : "b" ∉ record.freeVars [])
    (hw : (GExpr.var "w").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 21 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 63 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (certificate value dim D R M cmap off site record hv hs).packet.conditions env := by
  have eo (b : Nat) := FormalRV.QParam.EmbedMap.eval_cons_notFree off "b" b env [] ho
  have es (b : Nat) := FormalRV.QParam.EmbedMap.eval_cons_notFree site "b" b env [] hs
  have er (b : Nat) := FormalRV.QParam.EmbedMap.eval_cons_notFree record "b" b env [] hr
  have ei (b : Nat) : (inside site).eval (("b", b) :: env) [] =
      site.eval env [] + b * 21 := by
    simp [inside_eval, es, nexpr_eval]
  have sc := source_capture (operands value) (hygiene value hv)
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl, sc,
    by qppm_kernel_rfl, (by change _ ≤ 25; decide), ?_⟩
  apply (loop_conditions_iff _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨by omega, hrec, hfit, ?_⟩
  intro k hk
  dsimp only
  refine ⟨eo k, ?_, ?_, ?_⟩
  · rw [branch_lower_eval, record_inside_eval, er]
    simp [nexpr_eval]
    omega
  · rw [branch_upper_eval, record_inside_eval, er]
    simp [nexpr_eval]
    omega
  · apply branch_conditions
    · change 1 ≤ 23
      decide
    all_goals try simp only [record_inside_eval, ei, er, eo]
    all_goals simp [operands, targetWire, ShorShiftedCarry.localControl,
      ShorShiftedCarry.localScratch, nexpr_eval] at *
    all_goals omega

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMasked
