import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardConditions

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (certificate lower upper physical_admission)
attribute [local irreducible] certificate loopCertificate recordStep

theorem loop_physical_admission (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "k" ∉ off.freeVars []) (hs : "k" ∉ site.freeVars [])
    (hr : "k" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 103 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 309 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.conditions env := by
  rw [loop_conditions]
  dsimp only
  simp only [record_step_eval, Nat.zero_add, Nat.sub_zero]
  refine ⟨by omega, hrec, hfit, ?_⟩
  intro k hk
  let inner : VarEnv := ("k", k) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "k" k env [] ho
  have hsite : site.eval inner [] = site.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree site "k" k env [] hs
  have hrecord : record.eval inner [] = record.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree record "k" k env [] hr
  have hbits : (GExpr.var "bits").eval inner [] = (GExpr.var "bits").eval env [] := rfl
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [ShorPrintedShiftedCarry.lower]
    change R + (record.eval inner [] + k *
      (recordStep kind dim D R M cmap off record).eval inner []) = _
    rw [hrecord, record_step_eval]
    omega
  · rw [ShorPrintedShiftedCarry.upper]
    change R + (record.eval inner [] + k *
      (recordStep kind dim D R M cmap off record).eval inner []) + 309 = _
    rw [hrecord, record_step_eval]
    omega
  · apply physical_admission
    · simpa only [hbits] using hk
    · change off.eval inner [] + 3 * (GExpr.var "bits").eval inner [] + 5 ≤ D
      rw [hoff, hbits]
      exact hdata
    · rw [addIndex_eval, mulIndex_eval, hsite]
      change D + (site.eval env [] + k * 103) + 103 ≤ R
      omega
    · change R + (record.eval inner [] + k *
        (recordStep kind dim D R M cmap off record).eval inner []) + 309 ≤ M
      rw [hrecord, record_step_eval]
      omega
    · exact hfit

#verify_clean loop_physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry




