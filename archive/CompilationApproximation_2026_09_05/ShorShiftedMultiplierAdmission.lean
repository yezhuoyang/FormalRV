import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierFresh
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorShiftedMultiplierLayout
attribute [local irreducible] ShorShiftedModularComposition.called certificateAt recordStep

theorem physical_admission (value modulus : GExpr) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (hv : "b" ∉ value.freeVars []) (hn : "b" ∉ modulus.freeVars [])
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars []) (hsb : "b" ∉ site.freeVars [])
    (hsk : "k" ∉ site.freeVars []) (hsw : "w" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + (956 * (GExpr.var "bits").eval env [] + 63) *
      (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + (2868 * (GExpr.var "bits").eval env [] + 189) *
      (GExpr.var "bits").eval env [] ≤ M) (hfit : M < dim) :
    (certificateAt value modulus dim D R M cmap off site record hv hn (loop_hygiene site hsw)
      (inside_site_fresh "b" site (by decide) (by decide) hsb)
      (inside_site_fresh "k" site (by decide) (by decide) hsk)).packet.conditions env := by
  rw [conditions_iff]
  simp only [record_scalar]
  refine ⟨by omega, hrec, hfit, ?_⟩
  intro w hw
  let inner : VarEnv := ("w", w) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "w" w env [] how
  have hsite : site.eval inner [] = site.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree site "w" w env [] hsw
  have hrecord : record.eval inner [] = record.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree record "w" w env [] hrw
  have hbits : (GExpr.var "bits").eval inner [] = (GExpr.var "bits").eval env [] := rfl
  have hb := inside_site_fresh "b" site (by decide) (by decide) hsb
  have hk := inside_site_fresh "k" site (by decide) (by decide) hsk
  have hrb' : "b" ∉ (insideRecord dim D R M record).freeVars [] := by
    simp [insideRecord, FormalRV.Symbolic.NExpr.freeVars, hrb, record_b_free]
  have hrk' : "k" ∉ (insideRecord dim D R M record).freeVars [] := by
    simp [insideRecord, FormalRV.Symbolic.NExpr.freeVars, hrk, record_k_free]
  have intervals := ShorShiftedModularComposition.intervals value modulus dim D R M cmap off
    (insideSite site) (insideRecord dim D R M record) hv hn hb hk inner
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [intervals.1]
    change R + (record.eval inner [] + w * (recordStep dim D R M).eval inner []) = _
    rw [hrecord, record_scalar, hbits]
    ring
  · rw [intervals.2]
    change R + (record.eval inner [] + w * (recordStep dim D R M).eval inner []) +
      2868 * (GExpr.var "bits").eval inner [] + 189 = _
    rw [hrecord, record_scalar, hbits]
    ring
  · apply ShorShiftedModularComposition.physical_admission value modulus dim D R M cmap
      off (insideSite site) (insideRecord dim D R M record) inner hv hn
      hob hok hb hk hrb' hrk'
    · exact hw
    · simpa only [hoff, hbits] using hdata
    · have hm := Nat.mul_le_mul_left (956 * (GExpr.var "bits").eval env [] + 63)
        (Nat.succ_le_of_lt hw)
      rw [Nat.mul_succ] at hm
      change D + (insideSite site).eval inner [] +
        956 * (GExpr.var "bits").eval inner [] + 63 ≤ R
      simp only [insideSite, addIndex_eval, mulIndex_eval, loopOrdinal, nexpr_eval]
      change D + (site.eval inner [] + w * sitePitch.eval inner []) +
        956 * (GExpr.var "bits").eval env [] + 63 ≤ R
      rw [hsite, site_scalar, hbits, Nat.mul_comm w]
      omega
    · have hm := Nat.mul_le_mul_left (2868 * (GExpr.var "bits").eval env [] + 189)
        (Nat.succ_le_of_lt hw)
      rw [Nat.mul_succ] at hm
      change R + (record.eval inner [] + w * (recordStep dim D R M).eval inner []) +
        2868 * (GExpr.var "bits").eval inner [] + 189 ≤ M
      rw [hrecord, record_scalar, hbits, Nat.mul_comm w]
      omega
    · exact hfit

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMultiplierLoop
