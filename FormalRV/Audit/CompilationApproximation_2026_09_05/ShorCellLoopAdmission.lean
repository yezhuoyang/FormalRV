import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoopConditions
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellRecordLayout
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorCellLayout (sitePitch insideSite inside_fresh site_scalar)
attribute [local irreducible] ShorCell.certificate certificateAt recordStep

theorem physical_admission (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars [])
    (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars [])
    (hos : "s" ∉ off.freeVars [])
    (hor : "r" ∉ off.freeVars [])
    (hoj : "j" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars [])
    (hsk : "k" ∉ site.freeVars [])
    (hsw : "w" ∉ site.freeVars [])
    (hss : "s" ∉ site.freeVars [])
    (hsr : "r" ∉ site.freeVars [])
    (hsj : "j" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars [])
    (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars [])
    (hrs : "s" ∉ record.freeVars [])
    (hrr : "r" ∉ record.freeVars [])
    (hrj : "j" ∉ record.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] +
      4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + ((1912 * (GExpr.var "bits").eval env [] + 309) *
      (GExpr.var "bits").eval env [] + 12) * (GExpr.var "m").eval env [] ≤ R)
    (hrec : R + record.eval env [] + ((5736 * (GExpr.var "bits").eval env [] + 927) *
      (GExpr.var "bits").eval env [] + 36) * (GExpr.var "m").eval env [] ≤ M)
    (hfit : M < dim) :
    (certificateAt dim D R M cmap off site record hsb hsk hsw hss hsr hsj).packet.conditions
      env := by
  rw [conditions_iff]
  simp only [record_scalar]
  refine ⟨by omega, hrec, hfit, ?_⟩
  intro j hj
  let inner : VarEnv := ("j", j) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "j" j env [] hoj
  have hsite : site.eval inner [] = site.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree site "j" j env [] hsj
  have hrecord : record.eval inner [] = record.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree record "j" j env [] hrj
  have hbits : (GExpr.var "bits").eval inner [] = (GExpr.var "bits").eval env [] := rfl
  have hmvar : (GExpr.var "m").eval inner [] = (GExpr.var "m").eval env [] := rfl
  have hb := inside_fresh "b" site (by decide) (by decide) hsb
  have hk := inside_fresh "k" site (by decide) (by decide) hsk
  have hw := inside_fresh "w" site (by decide) (by decide) hsw
  have hs := inside_fresh "s" site (by decide) (by decide) hss
  have hr := inside_fresh "r" site (by decide) (by decide) hsr
  have intervals := ShorCell.intervals dim D R M cmap off (insideSite site)
    (insideRecord dim D R M record) hb hk hw hs hr inner
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [intervals.1]
    change R + (record.eval inner [] + j * (recordStep dim D R M).eval inner []) = _
    rw [hrecord, record_scalar, hbits]
    ring
  · rw [intervals.2]
    change R + (record.eval inner [] + j * (recordStep dim D R M).eval inner []) +
      (5736 * (GExpr.var "bits").eval inner [] + 927) *
        (GExpr.var "bits").eval inner [] + 36 = _
    rw [hrecord, record_scalar, hbits]
    ring
  · apply ShorCell.physical_admission dim D R M cmap
      off (insideSite site) (insideRecord dim D R M record) inner
      hob hok how hos hor hb hk hw hs hr
      (inside_record_fresh "b" dim D R M record (by decide) (by decide) hrb)
      (inside_record_fresh "k" dim D R M record (by decide) (by decide) hrk)
      (inside_record_fresh "w" dim D R M record (by decide) (by decide) hrw)
      (inside_record_fresh "s" dim D R M record (by decide) (by decide) hrs)
      (inside_record_fresh "r" dim D R M record (by decide) (by decide) hrr)
    · exact hj
    · simpa only [hoff, hbits, hmvar] using hdata
    · have hm := Nat.mul_le_mul_left
        ((1912 * (GExpr.var "bits").eval env [] + 309) * (GExpr.var "bits").eval env [] + 12)
        (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hm
      change D + (insideSite site).eval inner [] +
        (1912 * (GExpr.var "bits").eval inner [] + 309) *
          (GExpr.var "bits").eval inner [] + 12 ≤ R
      simp only [insideSite, addIndex_eval, mulIndex_eval, loopOrdinal, nexpr_eval]
      change D + (site.eval inner [] + j * sitePitch.eval inner []) +
        (1912 * (GExpr.var "bits").eval env [] + 309) *
          (GExpr.var "bits").eval env [] + 12 ≤ R
      rw [hsite, site_scalar, hbits, Nat.mul_comm j]
      omega
    · have hm := Nat.mul_le_mul_left
        ((5736 * (GExpr.var "bits").eval env [] + 927) * (GExpr.var "bits").eval env [] + 36)
        (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hm
      change R + (record.eval inner [] + j * (recordStep dim D R M).eval inner []) +
        (5736 * (GExpr.var "bits").eval inner [] + 927) *
          (GExpr.var "bits").eval inner [] + 36 ≤ M
      rw [hrecord, record_scalar, hbits, Nat.mul_comm j]
      omega
    · exact hfit

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellLoop
