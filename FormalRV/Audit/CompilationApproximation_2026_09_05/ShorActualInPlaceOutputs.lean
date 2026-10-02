import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorShiftedInPlace (site1 site2 records1 records2 finalScope finalRecords
  site1_fresh site2_fresh second)
attribute [local irreducible] ShorActualMultiplier.called ShorShiftedSwapCall.called

theorem exits (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    (called a dim D R M cmap off site record hb hk hw hs).packet.after = finalScope site ∧
      (called a dim D R M cmap off site record hb hk hw hs).packet.records =
        finalRecords dim D R M cmap record := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    rfl

theorem isExact (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    (called a dim D R M cmap off site record hb hk hw hs).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first a dim D R M cmap off site record hb hk hw).packet.isExact &&
    ((second dim D R M cmap off site record hs).packet.isExact &&
      (third a dim D R M cmap off site record hb hk hw).packet.isExact)) = true
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · exact ShorActualMultiplier.isExact a.a dim D R M cmap off site record
      a.a_b_free a.a_w_free hb hk hw
  · exact ShorShiftedSwapCall.isExact dim D R M (records1 dim D R M cmap record).cmap
      off (site1 site) (records1 dim D R M cmap record).base
      (site1_fresh "s" site (by decide) hs)
  · exact ShorActualMultiplier.isExact a.inverse dim D R M
      (records2 dim D R M cmap record).cmap off (site2 site)
      (records2 dim D R M cmap record).base a.inverse_b_free a.inverse_w_free
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
      (site2_fresh "w" site (by decide) hw)

theorem error_zero (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    ((called a dim D R M cmap off site record hb hk hw hs).packet.bounds env).error = 0 :=
  (called a dim D R M cmap off site record hb hk hw hs).packet.error_zero
    (isExact a dim D R M cmap off site record hb hk hw hs) env

theorem intervals (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (called a dim D R M cmap off site record hb hk hw hs).packet.lo env = R + record.eval env [] ∧
      (called a dim D R M cmap off site record hb hk hw hs).packet.hi env =
        R + record.eval env [] +
          (5736 * (GExpr.var "bits").eval env [] + 561) * (GExpr.var "bits").eval env [] := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact (ShorActualMultiplier.intervals a.a dim D R M cmap
      off site record a.a_b_free a.a_w_free hb hk hw env).1
  · unfold called
    rw [CertifiedPacket.call_upper]
    change (ShorActualMultiplier.called a.inverse dim D R M
      (records2 dim D R M cmap record).cmap off (site2 site)
      (records2 dim D R M cmap record).base a.inverse_b_free a.inverse_w_free
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
      (site2_fresh "w" site (by decide) hw)).packet.hi env = _
    rw [(ShorActualMultiplier.intervals a.inverse dim D R M
      (records2 dim D R M cmap record).cmap off (site2 site)
      (records2 dim D R M cmap record).base a.inverse_b_free a.inverse_w_free
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
      (site2_fresh "w" site (by decide) hw) env).2]
    simp only [records2, ShorShiftedSwapLoop.record_eval, records1,
      ShorShiftedMultiplierCall.record_eval]
    ring

#verify_clean exits
#verify_clean isExact
#verify_clean error_zero
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
