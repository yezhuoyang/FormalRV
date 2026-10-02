import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceChildren
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplierAdmission
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCallAdmission

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorShiftedInPlace (site1 site2 records1 records2
  site1_fresh site2_fresh records1_fresh records2_fresh second)
attribute [local irreducible] ShorActualMultiplier.called ShorShiftedSwapCall.called

theorem body_admission (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hob : "b" ∉ off.freeVars []) (hok : "k" ∉ off.freeVars [])
    (how : "w" ∉ off.freeVars []) (hos : "s" ∉ off.freeVars [])
    (hsb : "b" ∉ site.freeVars []) (hsk : "k" ∉ site.freeVars [])
    (hsw : "w" ∉ site.freeVars []) (hss : "s" ∉ site.freeVars [])
    (hrb : "b" ∉ record.freeVars []) (hrk : "k" ∉ record.freeVars [])
    (hrw : "w" ∉ record.freeVars []) (hrs : "s" ∉ record.freeVars [])
    (hdata : off.eval env [] + 3 * (GExpr.var "bits").eval env [] + 5 ≤ D)
    (hanc : D + site.eval env [] + (1912 * (GExpr.var "bits").eval env [] + 187) *
      (GExpr.var "bits").eval env [] ≤ R)
    (hrec : R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 561) *
      (GExpr.var "bits").eval env [] ≤ M) (hfit : M < dim) :
    (body a dim D R M cmap off site record hsb hsk hsw hss).packet.conditions env := by
  have ha : D + site.eval env [] +
      (956 * (GExpr.var "bits").eval env [] + 63) * (GExpr.var "bits").eval env [] +
      61 * (GExpr.var "bits").eval env [] +
      (956 * (GExpr.var "bits").eval env [] + 63) * (GExpr.var "bits").eval env [] ≤ R := by
    nlinarith only [hanc]
  have hr : R + record.eval env [] +
      (2868 * (GExpr.var "bits").eval env [] + 189) * (GExpr.var "bits").eval env [] +
      183 * (GExpr.var "bits").eval env [] +
      (2868 * (GExpr.var "bits").eval env [] + 189) * (GExpr.var "bits").eval env [] ≤ M := by
    nlinarith only [hrec]
  have e1 := ShorShiftedMultiplierCall.scope_eval site env
  have r1 := ShorShiftedMultiplierCall.record_eval dim D R M cmap record env
  change (site1 site).eval env [] = _ at e1
  change (records1 dim D R M cmap record).base.eval env [] = _ at r1
  have e2 := ShorShiftedSwapLoop.scope_eval (site1 site) env
  have r2 := ShorShiftedSwapLoop.record_eval (records1 dim D R M cmap record).cmap
    (records1 dim D R M cmap record).base env
  change (site2 site).eval env [] = _ at e2
  change (records2 dim D R M cmap record).base.eval env [] = _ at r2
  have h1 := ShorActualMultiplier.physical_admission a.a dim D R M cmap
    off site record a.a_b_free a.a_w_free env hob hok how hsb hsk hsw hrb hrk hrw
    hdata (by omega) (by omega) hfit
  have i1 := ShorActualMultiplier.intervals a.a dim D R M cmap
    off site record a.a_b_free a.a_w_free hsb hsk hsw env
  have h2 := ShorShiftedSwapCall.physical_admission dim D R M
    (records1 dim D R M cmap record).cmap off (site1 site)
    (records1 dim D R M cmap record).base env hos
    (site1_fresh "s" site (by decide) hss)
    (records1_fresh "s" dim D R M cmap record (by decide) hrs)
    hdata (by omega) (by omega) hfit
  have i2 := ShorShiftedSwapCall.intervals dim D R M
    (records1 dim D R M cmap record).cmap off (site1 site)
    (records1 dim D R M cmap record).base (site1_fresh "s" site (by decide) hss) env
  have h3 := ShorActualMultiplier.physical_admission a.inverse dim D R M
    (records2 dim D R M cmap record).cmap off (site2 site)
    (records2 dim D R M cmap record).base a.inverse_b_free a.inverse_w_free env hob hok how
    (site2_fresh "b" site (by decide) hsb) (site2_fresh "k" site (by decide) hsk)
    (site2_fresh "w" site (by decide) hsw)
    (records2_fresh "b" dim D R M cmap record (by decide) hrb)
    (records2_fresh "k" dim D R M cmap record (by decide) hrk)
    (records2_fresh "w" dim D R M cmap record (by decide) hrw)
    hdata (by omega) (by omega) hfit
  have i3 := ShorActualMultiplier.intervals a.inverse dim D R M
    (records2 dim D R M cmap record).cmap off (site2 site)
    (records2 dim D R M cmap record).base a.inverse_b_free a.inverse_w_free
    (site2_fresh "b" site (by decide) hsb) (site2_fresh "k" site (by decide) hsk)
    (site2_fresh "w" site (by decide) hsw) env
  change (first a dim D R M cmap off site record hsb hsk hsw).packet.conditions env ∧
    ((second dim D R M cmap off site record hss).packet.conditions env ∧
      (third a dim D R M cmap off site record hsb hsk hsw).packet.conditions env ∧ _) ∧ _
  refine ⟨h1, ⟨h2, h3, ?_⟩, ?_⟩
  all_goals simp only [first, second, third, CertifiedPacket.withExits,
    CertifiedFuel.increase, CertifiedPacket.seq, CitedPacketDraft.seq]
  · rw [i2.2, i3.1]
    omega
  · rw [i1.2, i2.1]
    omega

#verify_clean body_admission
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
