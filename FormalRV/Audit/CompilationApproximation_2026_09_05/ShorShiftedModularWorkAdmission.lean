import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCondAddAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompareAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedCondAdd.called ShorShiftedCompare.called
  ShorShiftedSubtract.called ShorShiftedCtrlCompare.called ShorShiftedFinalCopy.certificate

theorem work_admission (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hv : "b" ∉ value.freeVars []) (hn : "b" ∉ modulus.freeVars [])
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hw : (GExpr.var "w").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 956 * (GExpr.var "bits").eval env [] + 63 ≤ R)
    (hrec : R + record.eval env [] + 2868 * (GExpr.var "bits").eval env [] + 189 ≤ M)
    (hfit : M < dim) :
    (work value modulus dim D R M cmap off site record hv hn hsb hsk).packet.conditions
      env := by
  have e1 := ShorShiftedCondAdd.scope_eval site env
  have r1 := ShorShiftedCondAdd.record_eval dim D R M cmap
    off record env
  change (site1 site).eval env [] = _ at e1
  change (records1 dim D R M cmap off record).base.eval env [] = _ at r1
  have e2 := ShorShiftedCompare.scope_eval (site1 site) env
  have r2 := ShorShiftedCompare.record_eval dim D R M (records1 dim D R M cmap off record).cmap
    off (records1 dim D R M cmap off record).base env
  change (site2 site).eval env [] = _ at e2
  change (records2 dim D R M cmap off record).base.eval env [] = _ at r2
  have e3 := ShorShiftedFlagCondAdd.scope_eval (site2 site) env
  have r3 := ShorShiftedFlagCondAdd.record_eval dim D R M (records2 dim D R M cmap off record).cmap
    off (records2 dim D R M cmap off record).base env
  change (site3 site).eval env [] = _ at e3
  change (records3 dim D R M cmap off record).base.eval env [] = _ at r3
  have e4 := ShorShiftedCtrlCompare.scope_eval (site3 site) env
  have r4 := ShorShiftedCtrlCompare.record_eval dim D R M (records3 dim D R M cmap off record).cmap
    off (records3 dim D R M cmap off record).base env
  change (site4 site).eval env [] = _ at e4
  change (records4 dim D R M cmap off record).base.eval env [] = _ at r4
  have h1 := ShorShiftedCondAdd.physical_admission value dim D R M cmap
    off site record env hv hob hok hsb hsk hrb hrk hw hdata (by omega) (by omega) hfit
  have i1 := ShorShiftedCondAdd.intervals value dim D R M cmap off site record hv hsb hsk env
  have h2 := ShorShiftedCompare.physical_admission modulus dim D R M
    (records1 dim D R M cmap off record).cmap off (site1 site)
    (records1 dim D R M cmap off record).base env hn hob hok
    (site1_fresh "b" site (by decide) hsb) (site1_fresh "k" site (by decide) hsk)
    (records1_fresh "b" dim D R M cmap off record (by decide) hrb)
    (records1_fresh "k" dim D R M cmap off record (by decide) hrk)
    hdata (by omega) (by omega) hfit
  have i2 := ShorShiftedCompare.intervals modulus dim D R M
    (records1 dim D R M cmap off record).cmap off (site1 site)
    (records1 dim D R M cmap off record).base hn
    (site1_fresh "b" site (by decide) hsb) (site1_fresh "k" site (by decide) hsk) env
  have h3 := ShorShiftedSubtract.physical_admission modulus dim D R M
    (records2 dim D R M cmap off record).cmap off (site2 site)
    (records2 dim D R M cmap off record).base env hn hob hok
    (site2_fresh "b" site (by decide) hsb) (site2_fresh "k" site (by decide) hsk)
    (records2_fresh "b" dim D R M cmap off record (by decide) hrb)
    (records2_fresh "k" dim D R M cmap off record (by decide) hrk)
    hdata (by omega) (by omega) hfit
  have i3 := ShorShiftedSubtract.intervals modulus dim D R M
    (records2 dim D R M cmap off record).cmap off (site2 site)
    (records2 dim D R M cmap off record).base hn
    (site2_fresh "b" site (by decide) hsb) (site2_fresh "k" site (by decide) hsk) env
  have h4 := ShorShiftedCtrlCompare.physical_admission value dim D R M
    (records3 dim D R M cmap off record).cmap off (site3 site)
    (records3 dim D R M cmap off record).base env hv hob hok
    (site3_fresh "b" site (by decide) hsb) (site3_fresh "k" site (by decide) hsk)
    (records3_fresh "b" dim D R M cmap off record (by decide) hrb)
    (records3_fresh "k" dim D R M cmap off record (by decide) hrk)
    hw hdata (by omega) (by omega) hfit
  have i4 := ShorShiftedCtrlCompare.intervals value dim D R M
    (records3 dim D R M cmap off record).cmap off (site3 site)
    (records3 dim D R M cmap off record).base hv
    (site3_fresh "b" site (by decide) hsb) (site3_fresh "k" site (by decide) hsk) env
  have h5 := ShorShiftedFinalCopy.physical_admission dim D R M
    (records4 dim D R M cmap off record).cmap off (site4 site)
    (records4 dim D R M cmap off record).base env hw hdata (by omega) (by omega) hfit
  have i5 := ShorShiftedFinalCopy.intervals dim D R M
    (records4 dim D R M cmap off record).cmap off (site4 site)
    (records4 dim D R M cmap off record).base env
  change (first value dim D R M cmap off site record hv hsb hsk).packet.conditions env ∧
    (second modulus dim D R M cmap off site record hn hsb hsk).packet.conditions env ∧
    (third modulus dim D R M cmap off site record hn hsb hsk).packet.conditions env ∧
    (fourth value dim D R M cmap off site record hv hsb hsk).packet.conditions env ∧
    (fifth dim D R M cmap off site record).packet.conditions env ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
  all_goals simp only [first, second, third, fourth, fifth,
    CertifiedPacket.withExits, CertifiedFuel.increase]
  · rw [i1.2, i2.1]
    omega
  · rw [i2.2, i3.1]
    omega
  · rw [i3.2, i4.1]
    omega
  · rw [i4.2, i5.1]
    omega

#verify_clean work_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
