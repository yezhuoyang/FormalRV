import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedMaskedAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMasked.certificate ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called ShorShiftedCompareCopy.certificate

theorem physical_admission (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hv : "b" ∉ value.freeVars [])
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hw : (GExpr.var "w").eval env [] < (GExpr.var "bits").eval env [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + 248 * (GExpr.var "bits").eval env [] + 21 ≤ R)
    (hrec : R + record.eval env [] + 744 * (GExpr.var "bits").eval env [] + 63 ≤ M)
    (hfit : M < dim) :
    (called value dim D R M cmap off site record hv hsb hsk).packet.conditions env := by
  have e1 := ShorShiftedMasked.scope_eval site env
  have e2 := ShorShiftedForwardCarry.scope_scalar (site1 site) env
  have e3 := ShorShiftedCompareCopy.scope_scalar (site2 site) env
  have e4 := site4_scalar site env
  have r1 := ShorShiftedMasked.record_eval cmap record env
  have r2 := ShorShiftedForwardCarry.record_scalar .maj dim D R M cmap off
    (records1 cmap record).base env
  have r3 := ShorShiftedCompareCopy.record_scalar dim D R M cmap off
    (records2 dim D R M cmap off record).base env
  have r4 := records4_scalar dim D R M cmap off record env
  change (site1 site).eval env [] = _ at e1
  change (site2 site).eval env [] = _ at e2
  change (site3 site).eval env [] = _ at e3
  change (records1 cmap record).base.eval env [] = _ at r1
  change (records2 dim D R M cmap off record).base.eval env [] = _ at r2
  change (records3 dim D R M cmap off record).base.eval env [] = _ at r3
  have fresh1 (v : String) (hn : v ≠ "bits") (hr : v ∉ record.freeVars []) :
      v ∉ (records1 cmap record).base.freeVars [] :=
    ShorShiftedMasked.record_free v cmap record hn hr
  have fresh2 (v : String) (hn : v ≠ "bits") (hr : v ∉ record.freeVars []) :
      v ∉ (records2 dim D R M cmap off record).base.freeVars [] :=
    ShorShiftedForwardCarry.record_fresh .maj v dim D R M cmap off
      (records1 cmap record).base hn (fresh1 v hn hr)
  have fresh3 (v : String) (hn : v ≠ "bits") (hr : v ∉ record.freeVars []) :
      v ∉ (records3 dim D R M cmap off record).base.freeVars [] :=
    ShorShiftedCompareCopy.record_fresh v dim D R M cmap off
      (records2 dim D R M cmap off record).base (fresh2 v hn hr)
  have fresh4 (v : String) (hn : v ≠ "bits") (hr : v ∉ record.freeVars []) :
      v ∉ (records4 dim D R M cmap off record).base.freeVars [] :=
    ShorShiftedCarry.record_fresh .majInv v dim D R M
      (records3 dim D R M cmap off record).cmap off
      (records3 dim D R M cmap off record).base hn (fresh3 v hn hr)
  have h1 := ShorShiftedMasked.physical_admission
    (complement value) dim D R M cmap off site record env
    (complement_fresh value hv) hob hsb hrb hw hdata (by omega) (by omega) hfit
  have h2 := ShorShiftedMajorityClosed.physical_admission dim D R M cmap off (site1 site)
    (records1 cmap record).base env hok (site1_fresh "k" site (by decide) hsk)
    (fresh1 "k" (by decide) hrk) hdata (by omega) (by omega) hfit
  have h3 := ShorShiftedCompareCopy.physical_admission dim D R M cmap off (site2 site)
    (records2 dim D R M cmap off record).base env hdata (by omega) (by omega) hfit
  have h4 := ShorShiftedDescendingClosed.physical_admission .inverse dim D R M
    (records3 dim D R M cmap off record).cmap off (site3 site)
    (records3 dim D R M cmap off record).base env hok
    (site3_fresh "k" site (by decide) hsk) (fresh3 "k" (by decide) hrk)
    hdata (by omega) (by omega) hfit
  have h5 := ShorShiftedMasked.physical_admission
    (complement value) dim D R M
    (records4 dim D R M cmap off record).cmap off (site4 site)
    (records4 dim D R M cmap off record).base env (complement_fresh value hv) hob
    (site4_fresh "b" site (by decide) hsb) (fresh4 "b" (by decide) hrb)
    hw hdata (by omega) (by omega) hfit
  have i1 := ShorShiftedMasked.intervals (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hsb env
  have i2 := ShorShiftedCalledIntervals.majority dim D R M cmap off (site1 site)
    (records1 cmap record).base (site1_fresh "k" site (by decide) hsk) env
  have i3 := ShorShiftedCompareCopy.intervals dim D R M cmap off (site2 site)
    (records2 dim D R M cmap off record).base env
  have i4 := ShorShiftedCalledIntervals.descending .inverse dim D R M
    (records3 dim D R M cmap off record).cmap off (site3 site)
    (records3 dim D R M cmap off record).base (site3_fresh "k" site (by decide) hsk) env
  have i5 := ShorShiftedMasked.intervals (complement value) dim D R M
    (records4 dim D R M cmap off record).cmap off (site4 site)
    (records4 dim D R M cmap off record).base
      (complement_fresh value hv) (site4_fresh "b" site (by decide) hsb) env
  have binders : gadget.body.loopBinders = [] := by qppm_kernel_rfl
  have capture : SourceScopedSubstitution.avoidsCheck
      (gadget.params.zip (args value)) gadget.body = true := by
    simp [SourceScopedSubstitution.avoidsCheck, binders]
  unfold called
  refine ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    capture, by qppm_kernel_rfl, by decide, ?_⟩
  change (first value dim D R M cmap off site record hv hsb).packet.conditions env ∧
    ((second dim D R M cmap off site record hsk).packet.conditions env ∧
      ((third dim D R M cmap off site record).packet.conditions env ∧
        (fourth dim D R M cmap off site record hsk).packet.conditions env ∧
        (fifth value dim D R M cmap off site record hv hsb).packet.conditions env ∧
        _ ∧ _) ∧ _) ∧ _
  refine ⟨h1, ⟨h2, ⟨h3, h4, h5, ?_, ?_⟩, ?_⟩, ?_⟩
  all_goals simp only [first, second, third, fourth, fifth,
    CertifiedPacket.withExits, CertifiedFuel.increase, CertifiedPacket.seq,
    CertifiedPacket.seqRightLeft, CertifiedPacket.ofSummaries,
    CitedPacketDraft.seq, CitedPacketDraft.seqRightLeft]
  all_goals first
    | rw [i3.2, i4.1]; omega
    | rw [i4.2, i5.1]; omega
    | rw [i2.2, i3.1]; omega
    | rw [i1.2, i2.1]; omega

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
