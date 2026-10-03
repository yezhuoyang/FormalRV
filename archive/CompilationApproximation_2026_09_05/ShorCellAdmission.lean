import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPCallAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorCellControlCopyAt.certificate ShorMCP.called

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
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
    (hj : (GExpr.var "j").eval env [] < (GExpr.var "m").eval env [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] +
      4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + (1912 * (GExpr.var "bits").eval env [] + 309) *
      (GExpr.var "bits").eval env [] + 12 ≤ R)
    (hrec : R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 927) *
      (GExpr.var "bits").eval env [] + 36 ≤ M) (hfit : M < dim) :
    (certificate dim D R M cmap off site record hsb hsk hsw hss hsr).packet.conditions env := by
  let r1 := records1 dim D R M cmap off record
  let r2 := records2 dim D R M cmap off record
  have e1 := ShorCellControlCopy.scope_scalar site env
  have e2 := ShorMCP.scope_eval (site1 site) env
  have re1 := ShorCellControlCopy.record_scalar dim D R M cmap off record env
  have re2 := ShorMCP.record_eval dim D R M r1.cmap (.add off (.var "m")) r1.base env
  change (site1 site).eval env [] = _ at e1
  change (site2 site).eval env [] = _ at e2
  change r1.base.eval env [] = _ at re1
  change r2.base.eval env [] = _ at re2
  have h1 := ShorCellControlCopyAt.physical_admission dim D R M cmap
    off site record beforeBase env hj hdata
    (by nlinarith only [hanc]) (by nlinarith only [hrec]) hfit
  have i1 := ShorCellControlCopyAt.intervals dim D R M cmap off site record beforeBase env
  have hb' := site1_fresh "b" site hsb
  have hk' := site1_fresh "k" site hsk
  have hw' := site1_fresh "w" site hsw
  have hs' := site1_fresh "s" site hss
  have hr' := site1_fresh "r" site hsr
  have h2 := ShorMCP.physical_admission ShorActualInPlace.tripActuals dim D R M r1.cmap
    (.add off (.var "m")) (site1 site) r1.base env
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hob])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hok])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, how])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hos])
    (by simp [FormalRV.Symbolic.NExpr.freeVars, hor])
    hb' hk' hw' hs' hr'
    (records1_fresh "b" dim D R M cmap off record hrb)
    (records1_fresh "k" dim D R M cmap off record hrk)
    (records1_fresh "w" dim D R M cmap off record hrw)
    (records1_fresh "s" dim D R M cmap off record hrs)
    (records1_fresh "r" dim D R M cmap off record hrr)
    hdata (by nlinarith only [hanc, e1]) (by nlinarith only [hrec, re1]) hfit
  have i2 := ShorMCP.intervals ShorActualInPlace.tripActuals dim D R M r1.cmap
    (.add off (.var "m")) (site1 site) r1.base hb' hk' hw' hs' hr' env
  have h3 := ShorCellControlCopyAt.physical_admission dim D R M r2.cmap
    off (site2 site) r2.base afterBase env hj hdata
    (by nlinarith only [hanc, e1, e2]) (by nlinarith only [hrec, re1, re2]) hfit
  have i3 := ShorCellControlCopyAt.intervals dim D R M r2.cmap
    off (site2 site) r2.base afterBase env
  change ((first dim D R M cmap off site record).packet.conditions env ∧
    (middle dim D R M cmap off site record hsb hsk hsw hss hsr).packet.conditions env ∧ _) ∧
    (last dim D R M cmap off site record).packet.conditions env ∧ _
  refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
  all_goals simp only [first, middle, last, CertifiedPacket.withExits, CertifiedFuel.increase,
    CertifiedPacket.embedCall, CertifiedPacket.embed, CertifiedPacket.retarget,
    CertifiedPacket.retargetDraft, CitedPacketDraft.embed, CertifiedPacket.seq,
    CitedPacketDraft.seq]
  · rw [i1.2, i2.1]
    omega
  · rw [i2.2, i3.1]
    omega

#verify_clean physical_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
