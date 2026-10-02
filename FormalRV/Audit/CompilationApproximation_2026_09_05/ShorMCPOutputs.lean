import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPCall
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyWidth
import FormalRV.QParamSpecPPM.CertifiedCallExact
import FormalRV.QParamSpecPPM.CertifiedCallIntervals

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorMCPEncodeCall.called ShorActualInPlace.called
attribute [local irreducible] ShorMCPBeforeCopy.certificate ShorMCPAfterCopy.certificate
attribute [local irreducible] ShorMCPControlCopy.certificate records1 records2 records3 records4

variable (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
variable (cmap : ToCirc.CMap) (off site record : GExpr)
variable (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
variable (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
variable (hr : "r" ∉ site.freeVars [])

theorem exits :
    (called a dim D R M cmap off site record hb hk hw hs hr).packet.after = finalScope site ∧
      (called a dim D R M cmap off site record hb hk hw hs hr).packet.records =
        finalRecords dim D R M cmap off record := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_after]
    rfl
  · unfold called
    rw [CertifiedPacket.call_records]
    rfl

theorem isExact :
    (called a dim D R M cmap off site record hb hk hw hs hr).packet.isExact = true := by
  unfold called
  rw [CertifiedPacket.call_isExact]
  change ((first dim D R M cmap off site record hr).packet.isExact &&
    ((((beforeCopy dim D R M cmap off site record).packet.isExact &&
      (inPlace a dim D R M cmap off site record hb hk hw hs).packet.isExact) &&
      (afterCopy dim D R M cmap off site record).packet.isExact) &&
      (last dim D R M cmap off site record hr).packet.isExact)) = true
  simp only [Bool.and_eq_true]
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact ShorMCPEncodeCall.isExact dim D R M cmap off site record hr
  · exact ShorMCPBeforeCopy.isExact dim D R M _ _ _ _
  · exact ShorActualInPlace.isExact a dim D R M _ _ _ _ _ _ _ _
  · exact ShorMCPAfterCopy.isExact dim D R M _ _ _ _
  · exact ShorMCPEncodeCall.isExact dim D R M _ _ _ _ _

theorem error_zero (env : VarEnv) :
    ((called a dim D R M cmap off site record hb hk hw hs hr).packet.bounds env).error = 0 :=
  (called a dim D R M cmap off site record hb hk hw hs hr).packet.error_zero
    (isExact a dim D R M cmap off site record hb hk hw hs hr) env

theorem intervals (env : VarEnv) :
    (called a dim D R M cmap off site record hb hk hw hs hr).packet.lo env =
      R + record.eval env [] ∧
    (called a dim D R M cmap off site record hb hk hw hs hr).packet.hi env =
      R + record.eval env [] + (5736 * (GExpr.var "bits").eval env [] + 927) *
        (GExpr.var "bits").eval env [] + 18 := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact (ShorMCPEncodeCall.intervals dim D R M cmap off site record hr env).1
  · unfold called
    rw [CertifiedPacket.call_upper]
    change (ShorMCPEncodeCall.called dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base
      (site4_fresh "r" site (by decide) hr)).packet.hi env = _
    rw [(ShorMCPEncodeCall.intervals dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base
      (site4_fresh "r" site (by decide) hr) env).2]
    simp only [records4, ShorMCPControlCopy.record_scalar, records3,
      ShorShiftedInPlace.record_eval, records2, ShorMCPControlCopy.record_scalar,
      records1, ShorMCPEncodeLoop.record_eval]
    ring

#verify_clean exits
#verify_clean isExact
#verify_clean error_zero
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
