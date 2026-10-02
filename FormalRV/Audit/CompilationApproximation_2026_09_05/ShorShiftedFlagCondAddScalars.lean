import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAddOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
attribute [local irreducible] ShorShiftedFlagMasked.certificate ShorShiftedAdder.called

theorem scope_free (v : String) (site : GExpr) (hv : v ≠ "bits")
    (hs : v ∉ site.freeVars []) : v ∉ (finalScope site).next.freeVars [] := by
  apply ShorShiftedFlagMasked.scope_free _ _ hv
  apply ShorShiftedAdder.final_scope_free _ _ hv
  exact ShorShiftedFlagMasked.scope_free v site hv hs

theorem record_free (v : String) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off record : GExpr) (hv : v ≠ "bits") (hr : v ∉ record.freeVars []) :
    v ∉ (finalRecords dim D R M cmap off record).base.freeVars [] := by
  apply ShorShiftedFlagMasked.record_free _ _ _ hv
  apply ShorShiftedAdder.final_record_free _ _ _ _ _ _ _ _ hv
  exact ShorShiftedFlagMasked.record_free v cmap record hv hr

theorem intervals (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called value dim D R M cmap off site record hv hb hk).packet.lo env =
        R + record.eval env [] ∧
      (called value dim D R M cmap off site record hv hb hk).packet.hi env =
        R + record.eval env [] + 744 * (GExpr.var "bits").eval env [] := by
  constructor
  · unfold called
    rw [CertifiedPacket.call_lower]
    exact (ShorShiftedFlagMasked.intervals value dim D R M cmap off site record hv hb env).1
  · have h := ShorShiftedFlagMasked.intervals value dim D R M cmap off
      (ShorShiftedAdder.finalScope (ShorShiftedFlagMasked.exitScope site).next).next
      (ShorShiftedAdder.finalRecords dim D R M cmap off
        (ShorShiftedFlagMasked.exitRecords cmap record).base).base hv
      (ShorShiftedAdder.final_scope_free "b" _ (by decide)
        (ShorShiftedFlagMasked.scope_free "b" site (by decide) hb)) env
    unfold called
    rw [CertifiedPacket.call_upper]
    change (third value dim D R M cmap off site record hv hb).packet.hi env = _
    unfold third
    rw [h.2, ShorShiftedAdder.final_record_eval, ShorShiftedFlagMasked.record_eval]
    omega

#verify_clean scope_free
#verify_clean record_free
#verify_clean intervals
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
