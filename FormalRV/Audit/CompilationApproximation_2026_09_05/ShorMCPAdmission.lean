import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeCallAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceCallAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorMCPEncodeCall.called ShorMCPControlCopy.certificate
attribute [local irreducible] ShorMCPBeforeCopy.certificate ShorMCPAfterCopy.certificate
attribute [local irreducible] ShorActualInPlace.called

theorem body_admission (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars [])
    (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars [])
    (hos : "s" ∉ off.freeVars [])
    (hor : "r" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars [])
    (hsk : "k" ∉ site.freeVars [])
    (hsw : "w" ∉ site.freeVars [])
    (hss : "s" ∉ site.freeVars [])
    (hsr : "r" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars [])
    (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars [])
    (hrs : "s" ∉ record.freeVars [])
    (hrr : "r" ∉ record.freeVars [])
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + (1912 * (GExpr.var "bits").eval env [] + 309) *
      (GExpr.var "bits").eval env [] + 6 ≤ R)
    (hrec : R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 927) *
      (GExpr.var "bits").eval env [] + 18 ≤ M) (hfit : M < dim) :
    (body a dim D R M cmap off site record hsb hsk hsw hss hsr).packet.conditions env := by
  let r1 := records1 cmap record
  let r2 := records2 dim D R M cmap off record
  let r3 := records3 dim D R M cmap off record
  let r4 := records4 dim D R M cmap off record
  have e1 := ShorMCPEncodeLoop.scope_eval site env
  have e2 := ShorMCPControlCopy.scope_scalar (site1 site) env
  have e3 := ShorShiftedInPlace.scope_eval (site2 site) env
  have e4 := ShorMCPControlCopy.scope_scalar (site3 site) env
  change (site1 site).eval env [] = _ at e1
  change (site2 site).eval env [] = _ at e2
  change (site3 site).eval env [] = _ at e3
  change (site4 site).eval env [] = _ at e4
  have re1 := ShorMCPEncodeLoop.record_eval cmap record env
  have re2 := ShorMCPControlCopy.record_scalar dim D R M r1.cmap off r1.base env
  have re3 := ShorShiftedInPlace.record_eval dim D R M r2.cmap r2.base env
  have re4 := ShorMCPControlCopy.record_scalar dim D R M r3.cmap off r3.base env
  change r1.base.eval env [] = _ at re1
  change r2.base.eval env [] = _ at re2
  change r3.base.eval env [] = _ at re3
  change r4.base.eval env [] = _ at re4
  have h1 := ShorMCPEncodeCall.physical_admission dim D R M cmap off site record env
    hor hsr hrr hdata (by nlinarith only [hanc]) (by nlinarith only [hrec]) hfit
  have i1 := ShorMCPEncodeCall.intervals dim D R M cmap off site record hsr env
  have h2 := ShorMCPBeforeCopy.physical_admission dim D R M r1.cmap
    off (site1 site) r1.base env hdata
    (by nlinarith only [hanc, e1]) (by nlinarith only [hrec, re1]) hfit
  have i2 := ShorMCPBeforeCopy.intervals dim D R M r1.cmap off (site1 site) r1.base env
  have hb' := site2_fresh "b" site (by decide) hsb
  have hk' := site2_fresh "k" site (by decide) hsk
  have hw' := site2_fresh "w" site (by decide) hsw
  have hs' := site2_fresh "s" site (by decide) hss
  have h3 := ShorActualInPlace.physical_admission a dim D R M r2.cmap
    (.add off (.var "bits")) (site2 site) r2.base env
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hob])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hok])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, how])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hos])
    hb' hk' hw' hs'
    (records2_fresh "b" dim D R M cmap off record (by decide) hrb)
    (records2_fresh "k" dim D R M cmap off record (by decide) hrk)
    (records2_fresh "w" dim D R M cmap off record (by decide) hrw)
    (records2_fresh "s" dim D R M cmap off record (by decide) hrs)
    (by simpa only [nexpr_eval] using (show off.eval env [] +
      (GExpr.var "bits").eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D by omega))
    (by nlinarith only [hanc, e1, e2]) (by nlinarith only [hrec, re1, re2]) hfit
  have i3 := ShorActualInPlace.intervals a dim D R M r2.cmap
    (.add off (.var "bits")) (site2 site) r2.base hb' hk' hw' hs' env
  have h4 := ShorMCPAfterCopy.physical_admission dim D R M r3.cmap
    off (site3 site) r3.base env hdata
    (by nlinarith only [hanc, e1, e2, e3])
    (by nlinarith only [hrec, re1, re2, re3]) hfit
  have i4 := ShorMCPAfterCopy.intervals dim D R M r3.cmap off (site3 site) r3.base env
  have hr' := site4_fresh "r" site (by decide) hsr
  have h5 := ShorMCPEncodeCall.physical_admission dim D R M r4.cmap
    off (site4 site) r4.base env hor hr'
    (records4_fresh "r" dim D R M cmap off record (by decide) hrr) hdata
    (by nlinarith only [hanc, e1, e2, e3, e4])
    (by nlinarith only [hrec, re1, re2, re3, re4]) hfit
  have i5 := ShorMCPEncodeCall.intervals dim D R M r4.cmap off (site4 site) r4.base hr' env
  change (first dim D R M cmap off site record hsr).packet.conditions env ∧
    (((beforeCopy dim D R M cmap off site record).packet.conditions env ∧
      (inPlace a dim D R M cmap off site record hsb hsk hsw hss).packet.conditions env ∧ _) ∧
      (afterCopy dim D R M cmap off site record).packet.conditions env ∧
      (last dim D R M cmap off site record hsr).packet.conditions env ∧ _ ∧ _) ∧ _
  refine ⟨h1, ⟨⟨h2, h3, ?_⟩, h4, h5, ?_, ?_⟩, ?_⟩
  all_goals simp only [first, beforeCopy, inPlace, afterCopy, last,
    CertifiedPacket.withExits, CertifiedFuel.increase, CertifiedPacket.embedCall,
    CertifiedPacket.retarget, CertifiedPacket.retargetDraft, CertifiedPacket.embed,
    CitedPacketDraft.embed, CertifiedPacket.seq, CitedPacketDraft.seq,
    CertifiedPacket.seqLeftRight, CertifiedPacket.ofSummaries, CitedPacketDraft.seqLeftRight]
  · rw [i2.2, i3.1]
    omega
  · rw [i3.2, i4.1]
    omega
  · rw [i4.2, i5.1]
    omega
  · rw [i1.2, i2.1]
    omega

#verify_clean body_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
