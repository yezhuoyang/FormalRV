import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompareOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompare
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedConstant.certificate ShorShiftedMajorityClosed.called
  ShorShiftedDescendingClosed.called

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] :=
  ShorShiftedConstant.scope_free v (site4 site) hv (site4_fresh v site hv hs)

theorem record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedConstant.record_free _ _ _ hv
  apply ShorShiftedCarry.record_fresh _ _ _ _ _ _ _ _ _ hv
  apply ShorShiftedCompareCopy.record_fresh
  apply ShorShiftedForwardCarry.record_fresh _ _ _ _ _ _ _ _ _ hv
  exact ShorShiftedConstant.record_free v cmap record hv hr

theorem intervals (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.lo env =
        R + record.eval env [] ∧
      (called value dim D R M cmap off site record hv hb hk).packet.hi env =
        R + record.eval env [] + 636 * (GExpr.var "bits").eval env [] + 63 := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact (ShorShiftedConstant.intervals (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hb env).1
  · unfold called
    rw [CertifiedPacket.call_upper]
    change (fifth value dim D R M cmap off site record hv hb).packet.hi env = _
    unfold fifth
    rw [(ShorShiftedConstant.intervals (complement value) dim D R M
      (records4 dim D R M cmap off record).cmap off (site4 site)
      (records4 dim D R M cmap off record).base (complement_fresh value hv)
      (site4_fresh "b" site (by decide) hb) env).2, records4_scalar]
    omega

#verify_clean scope_free
#verify_clean record_free
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCompare
