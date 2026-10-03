import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceCall

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedMultiplierCall.called ShorShiftedSwapCall.called

theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hb hk hw hs).packet.after = finalScope site ∧
      (called dim D R M cmap off site record hb hk hw hs).packet.records =
        finalRecords dim D R M cmap record := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    rfl

theorem scope_eval (site : GExpr) (env : VarEnv) :
    (finalScope site).next.eval env [] = site.eval env [] +
      (1912 * (GExpr.var "bits").eval env [] + 187) * (GExpr.var "bits").eval env [] := by
  simp only [finalScope, ShorShiftedMultiplierCall.scope_eval, site2,
    ShorShiftedSwapLoop.scope_eval, site1, ShorShiftedMultiplierCall.scope_eval]
  ring

theorem record_eval (dim D R M : Nat) (cmap : ToCirc.CMap)
    (record : GExpr) (env : VarEnv) :
    (finalRecords dim D R M cmap record).base.eval env [] = record.eval env [] +
      (5736 * (GExpr.var "bits").eval env [] + 561) * (GExpr.var "bits").eval env [] := by
  simp only [finalRecords, ShorShiftedMultiplierCall.record_eval, records2,
    ShorShiftedSwapLoop.record_eval, records1, ShorShiftedMultiplierCall.record_eval]
  ring

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hb hk hw hs).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first dim D R M cmap off site record hb hk hw).packet.isExact &&
    ((second dim D R M cmap off site record hs).packet.isExact &&
      (third dim D R M cmap off site record hb hk hw).packet.isExact)) = true
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · exact ShorShiftedMultiplierCall.isExact false dim D R M cmap off site record hb hk hw
  · exact ShorShiftedSwapCall.isExact dim D R M (records1 dim D R M cmap record).cmap
      off (site1 site) (records1 dim D R M cmap record).base
      (site1_fresh "s" site (by decide) hs)
  · exact ShorShiftedMultiplierCall.isExact true dim D R M
      (records2 dim D R M cmap record).cmap off (site2 site)
      (records2 dim D R M cmap record).base
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
      (site2_fresh "w" site (by decide) hw)

theorem error_zero (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    ((called dim D R M cmap off site record hb hk hw hs).packet.bounds env).error = 0 :=
  (called dim D R M cmap off site record hb hk hw hs).packet.error_zero
    (isExact dim D R M cmap off site record hb hk hw hs) env

theorem intervals (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hb hk hw hs).packet.lo env = R + record.eval env [] ∧
      (called dim D R M cmap off site record hb hk hw hs).packet.hi env =
        R + record.eval env [] +
          (5736 * (GExpr.var "bits").eval env [] + 561) * (GExpr.var "bits").eval env [] := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact (ShorShiftedMultiplierCall.intervals false dim D R M cmap
      off site record hb hk hw env).1
  · unfold called
    rw [CertifiedPacket.call_upper]
    change (ShorShiftedMultiplierCall.called true dim D R M
      (records2 dim D R M cmap record).cmap off (site2 site)
      (records2 dim D R M cmap record).base
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
      (site2_fresh "w" site (by decide) hw)).packet.hi env = _
    rw [(ShorShiftedMultiplierCall.intervals true dim D R M
      (records2 dim D R M cmap record).cmap off (site2 site)
      (records2 dim D R M cmap record).base
      (site2_fresh "b" site (by decide) hb) (site2_fresh "k" site (by decide) hk)
      (site2_fresh "w" site (by decide) hw) env).2]
    simp only [records2, ShorShiftedSwapLoop.record_eval, records1,
      ShorShiftedMultiplierCall.record_eval]
    ring

#verify_clean exits
#verify_clean scope_eval
#verify_clean record_eval
#verify_clean isExact
#verify_clean error_zero
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
