import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLeafFacts

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
attribute [local irreducible] ShorPrintedMCPEncodeLeaf.called certificateAt recordStep

theorem physical_admission (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (ho : "r" ∉ off.freeVars []) (hs : "r" ∉ site.freeVars [])
    (hr : "r" ∉ record.freeVars [])
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 61 * (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + 183 * (GExpr.var "bits").eval env [] ≤ M)
    (hfit : M < dim) :
    (certificateAt dim D R M cmap off site record hs).packet.conditions env := by
  rw [conditions_iff]
  simp only [record_scalar]
  refine ⟨by omega, hrec, hfit, ?_⟩
  intro s hlt
  let inner : VarEnv := ("r", s) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "r" s env [] ho
  have hsite : site.eval inner [] = site.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree site "r" s env [] hs
  have hrecord : record.eval inner [] = record.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree record "r" s env [] hr
  have hbits : (GExpr.var "bits").eval inner [] = (GExpr.var "bits").eval env [] := rfl
  have intervals := ShorPrintedMCPEncodeLeaf.intervals dim D R M cmap off
    (insideSite site) (insideRecord record) inner
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [intervals.1]
    change R + (record.eval inner [] + s * recordStep.eval inner []) = _
    rw [hrecord, record_scalar]
    omega
  · rw [intervals.2]
    change R + (record.eval inner [] + s * recordStep.eval inner []) + 183 = _
    rw [hrecord, record_scalar]
    omega
  · apply ShorPrintedMCPEncodeLeaf.physical_admission dim D R M cmap off
      (insideSite site) (insideRecord record) inner
    · exact hlt
    · simpa only [hoff, hbits] using hdata
    · simp only [insideSite, addIndex_eval, mulIndex_eval, loopOrdinal, nexpr_eval]
      change D + (site.eval inner [] + s * 61) + 61 ≤ R
      rw [hsite]
      omega
    · change R + (record.eval inner [] + s * recordStep.eval inner []) + 183 ≤ M
      rw [hrecord, record_scalar]
      omega
    · exact hfit

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPEncodeLoop
